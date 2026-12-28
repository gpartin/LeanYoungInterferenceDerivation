"""Double-precision diagnostic for the raw V3.7 screen adjoint.

The reversed flight is a numerical reconstruction. Its return error is
reported and is not a rigorous bound on the intermediate fields.
"""

import json
import argparse
import numpy as np
from numba import njit, prange, set_num_threads, get_num_threads

import live_slit_wall_comparison as campaign
from live_slit_controls import step as reference

set_num_threads(min(2,get_num_threads()))

@njit(inline="always")
def difference_at(q, x, y, shot, u, d, l, r):
    return (20*q[x,y,shot] - 4*(q[u,y,shot]+q[d,y,shot]+q[x,l,shot]+q[x,r,shot])
            - (q[u,l,shot]+q[u,r,shot]+q[d,l,shot]+q[d,r,shot]))

@njit(inline="always")
def square_abs(x):
    return x.real*x.real + x.imag*x.imag

@njit(parallel=True)
def compiled_step_into(old, now, dt, result, area):
    p,b,u,v = now[0],now[1],now[2],now[3]
    height,width,shots = p.shape
    for i in prange(height):
        for j in range(width):
            for s in range(shots):
                area[i,j,s] = u[i,j,s]*b[i,j,s] - v[i,j,s]*p[i,j,s]
    for i in prange(height):
        upper = (i-1) % height
        lower = (i+1) % height
        for j in range(width):
            left = (j-1) % width
            right = (j+1) % width
            for s in range(shots):
                pm,bm,um,vm = p[i,j,s],b[i,j,s],u[i,j,s],v[i,j,s]
                m = square_abs(pm)+square_abs(bm)
                chi = square_abs(um)+square_abs(vm)
                g = difference_at(area,i,j,s,upper,lower,left,right)
                du = difference_at(u,i,j,s,upper,lower,left,right)
                dv = difference_at(v,i,j,s,upper,lower,left,right)
                restoring = m+3*(chi-361)**5/19**8
                a = m+chi
                result[0,i,j,s] = 2*pm-old[0,i,j,s]-dt*dt*(a*pm-2*vm.conjugate()*g/361)
                result[1,i,j,s] = 2*bm-old[1,i,j,s]-dt*dt*(a*bm+2*um.conjugate()*g/361)
                result[2,i,j,s] = 2*um-old[2,i,j,s]-dt*dt*(restoring*um+2*du+2*bm.conjugate()*g/361)
                result[3,i,j,s] = 2*vm-old[3,i,j,s]-dt*dt*(restoring*vm+2*dv-2*pm.conjugate()*g/361)


@njit
def compiled_step(old, now, dt):
    result = np.empty_like(now)
    area = np.empty_like(now[0])
    compiled_step_into(old, now, dt, result, area)
    return result


@njit(parallel=True)
def back_step(future, now, field, dt):
    depth, width = field.shape[1:3]
    area = np.empty((depth,width,1), dtype=np.complex128)
    delta_area = np.empty_like(now[0])
    result = np.empty_like(now)
    for i in prange(depth):
        for j in range(width):
            p,b,u,v = field[:,i,j,0]
            area[i,j,0] = u*b-v*p
            for s in range(now.shape[3]):
                dp,db,du,dv = now[:,i,j,s]
                delta_area[i,j,s] = du*b+u*db-dv*p-v*dp
    for i in prange(depth):
        down = (i-1)%depth
        up = (i+1)%depth
        for j in range(width):
            left = (j-1)%width
            right = (j+1)%width
            p,b,u,v = field[:,i,j,0]
            m = square_abs(p)+square_abs(b)
            r = square_abs(u)+square_abs(v)
            msum = m+r
            well = 3*(r-361)**5/19**8
            well_deriv = 15*(r-361)**4/19**8
            g = difference_at(area,i,j,0,down,up,left,right)
            for s in range(now.shape[3]):
                dp,db,du,dv = now[:,i,j,s]
                dm = 2*(p.conjugate()*dp+b.conjugate()*db).real
                dr = 2*(u.conjugate()*du+v.conjugate()*dv).real
                dg = difference_at(delta_area,i,j,s,down,up,left,right)
                lu = difference_at(now[2],i,j,s,down,up,left,right)
                lv = difference_at(now[3],i,j,s,down,up,left,right)
                fp = msum*dp+(dm+dr)*p-2*(dv.conjugate()*g+v.conjugate()*dg)/361
                fb = msum*db+(dm+dr)*b+2*(du.conjugate()*g+u.conjugate()*dg)/361
                fu = (m+well)*du+(dm+well_deriv*dr)*u+2*lu+2*(db.conjugate()*g+b.conjugate()*dg)/361
                fv = (m+well)*dv+(dm+well_deriv*dr)*v+2*lv-2*(dp.conjugate()*g+p.conjugate()*dg)/361
                result[0,i,j,s] = 2*dp-future[0,i,j,s]-dt*dt*fp
                result[1,i,j,s] = 2*db-future[1,i,j,s]-dt*dt*fb
                result[2,i,j,s] = 2*du-future[2,i,j,s]-dt*dt*fu
                result[3,i,j,s] = 2*dv-future[3,i,j,s]-dt*dt*fv
    return result


def verify():
    rng = np.random.default_rng(37)
    def field():
        return rng.normal(size=(4,8,9,1)) + 1j*rng.normal(size=(4,8,9,1))
    q, a, b = field(), field(), field()
    zero = np.zeros_like(q)
    dt, eps = 1/128, 3e-6
    tangent_a = back_step(zero,a,q,dt)
    tangent_b = back_step(zero,b,q,dt)
    finite_difference = (reference(zero,q+eps*a,dt)-reference(zero,q-eps*a,dt))/(2*eps)
    np.testing.assert_allclose(tangent_a,finite_difference,atol=4e-9,rtol=3e-9)
    np.testing.assert_allclose(np.vdot(a,tangent_b).real,np.vdot(tangent_a,b).real,atol=3e-12)
    np.testing.assert_allclose(compiled_step(a,q,dt),reference(a,q,dt),atol=2e-14,rtol=2e-14)


def initial_flight(offsets):
    dt = 1/128
    k, omega, speed = campaign.packet_geometry(dt)
    nx,ny = 390,224
    wall = 22*campaign.material_masks((nx,ny),(0,5,10))[:, :, 0]
    radius, _, force = campaign.balance_chi(wall)
    x = np.arange(nx)[:, None]
    q0 = np.zeros((4,nx,ny,1), dtype=np.complex128)
    q1 = np.zeros_like(q0)
    cosine = 1-dt*dt*(wall**2+radius**2)/2
    sine = np.sqrt(1-cosine*cosine)
    q0[0,:,:,0] = wall*(cosine-1j*sine)
    q1[0,:,:,0] = wall
    q0[2,:,:,0] = q1[2,:,:,0] = radius
    q0[3,:,:,0] = campaign.incident_carrier(x,-dt,0.05,k,speed)
    q1[3,:,:,0] = campaign.incident_carrier(x,0,0.05,k,speed)
    times = dt*np.arange(7016)
    arrivals = (39 + np.hypot(100,np.asarray(offsets)))/speed
    y = ny//2 + np.asarray(offsets)
    demod = dt*np.maximum(1-((times[:,None]-arrivals[None,:])/7)**2,0)**2
    demod = demod*np.exp(1j*omega*times[:,None])
    return q0, q1, dt, y, demod, wall, radius, cosine, sine, force


def run(offsets, checkpoint_stride=0):
    q0, q1, dt, y, demod, wall, radius, cosine, sine, force = initial_flight(offsets)
    nx, ny = radius.shape
    times = range(len(demod))
    qold,qnow = q0,q1
    tones = np.zeros(len(y),complex)
    peak = np.zeros(4)
    checkpoints = {}
    for n in range(len(times)):
        tones += demod[n]*qnow[3,170,y,0]
        peak = np.maximum(peak, np.max(abs(qnow), axis=(1,2,3)))
        if n+1 < len(times):
            qnext = compiled_step(qold,qnow,dt)
            if checkpoint_stride and n and n % checkpoint_stride == 0:
                checkpoints[n] = (qnow,qnext)
            qold,qnow = qnow,qnext
    print(json.dumps({"phase":"forward","tones":abs(tones).tolist(),"startup_force":force,"trajectory_field_max":peak.tolist()}),flush=True)
    # At the last observed layer both later dual boundary conditions are zero.
    qlast = compiled_step(qold,qnow,dt)
    qfuture,qcenter = qlast,qnow
    zfuture = np.zeros((4,nx,ny,2*len(y)), dtype=np.complex128)
    znow = np.zeros_like(zfuture)
    summed = np.zeros(2*len(y))
    maximum = np.zeros_like(summed)
    max_checkpoint_error = 0.
    for n in reversed(range(len(times))):
        if n in checkpoints:
            saved_center,saved_future = checkpoints[n]
            max_checkpoint_error = max(
                max_checkpoint_error,
                float(np.max(abs(qcenter-saved_center))),
                float(np.max(abs(qfuture-saved_future))),
            )
            qcenter,qfuture = saved_center,saved_future
        norm = np.sum(np.abs(znow.real)+np.abs(znow.imag),axis=(0,1,2))
        summed += norm
        maximum = np.maximum(maximum,norm)
        zold = back_step(zfuture,znow,qcenter,dt)
        for s, index in enumerate(y):
            zold[3,170,index,2*s] += demod[n,s].conjugate()
            zold[3,170,index,2*s+1] += 1j*demod[n,s].conjugate()
        zfuture,znow = znow,zold
        qfuture,qcenter = qcenter,compiled_step(qfuture,qcenter,dt)
        if n % 2048 == 0 and n:
            print(json.dumps({"phase":"backward","remaining":n,"norm":norm.tolist()}),flush=True)
    derivative = np.zeros_like(q0[0,:,:,0])
    mask = wall>0
    dcosine = -dt*dt*radius[mask]
    derivative[mask] = wall[mask]*dcosine*(1+1j*cosine[mask]/sine[mask])
    correlated = znow[2].real-zfuture[2].real
    correlated -= (zfuture[0].conjugate()*derivative[:,:,None]).real
    r0 = np.max(abs(qcenter-q0))
    r1 = np.max(abs(qfuture-q1))
    print(json.dumps({
        "phase":"complete", "receiver_offsets":offsets,
        "forward_defect_l1_weights":summed.tolist(), "peak_l1_weights":maximum.tolist(),
        "both_seed_axial_radius_l1_weights":np.sum(abs(correlated),axis=(0,1)).tolist(),
        "reverse_roundtrip_max": [float(r0),float(r1)],
        "checkpoint_stride":checkpoint_stride, "max_checkpoint_reconstruction_error":max_checkpoint_error,
        "finite_difference_and_symmetry_control_passed": True,
    }),flush=True)


if __name__ == "__main__":
    verify()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("offsets", type=int, nargs="*", default=[19])
    parser.add_argument("--checkpoint-stride", type=int, default=0)
    options = parser.parse_args()
    if any(abs(y) > 60 for y in options.offsets) or options.checkpoint_stride < 0:
        parser.error("Use screen offsets within 60 cubes and a nonnegative checkpoint stride.")
    run(options.offsets, options.checkpoint_stride)
