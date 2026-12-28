"""Resolve the four causal screen contributions from the same live V3.7 shot."""

import argparse
import json
import time

import numpy as np
from numba import config, njit, prange, set_num_threads

from layered_fixed_scale_probe import frozen_axial_step, prepare, verify_frozen_axial
from layered_wall_adjoint_probe import compiled_step_into, difference_at, square_abs, verify


@njit(parallel=True)
def store_chi_density(live, density):
    for i in prange(density.shape[0]):
        for j in range(density.shape[1]):
            density[i, j, 0] = square_abs(live[2, i, j, 0])+square_abs(live[3, i, j, 0])


@njit(inline="always")
def chi_difference_sq(a, b, i, j, x, y):
    return (square_abs(a[2, i, j, 0]-b[2, x, y, 0]) +
            square_abs(a[3, i, j, 0]-b[3, x, y, 0]))


@njit(parallel=True)
def advance_channels(old, now, target, before, live, after, area, density, cut, step):
    nx, ny = area.shape[:2]
    for i in prange(cut, nx):
        up, down = i-1, (i+1) % nx
        for j in range(ny):
            left, right = (j-1) % ny, (j+1) % ny
            signal = live[3, i, j, 0]
            p = live[0, i, j, 0]
            matter = -(square_abs(p)+square_abs(live[1, i, j, 0]))*signal
            defect = square_abs(live[2, i, j, 0])+square_abs(signal)-361
            well = -3*defect**5*signal/19**8
            g = difference_at(area, i, j, 0, up, down, left, right)
            reciprocal = 2*p.conjugate()*g/361
            interface = 0j
            if i == cut or i == nx-1:
                neighbor = up if i == cut else down
                interface = 2*(4*live[3, neighbor, j, 0] +
                               live[3, neighbor, left, 0]+live[3, neighbor, right, 0])
            for k, drive in enumerate((interface, matter, well, reciprocal)):
                spring = difference_at(now[k], i, j, 0, up, down, left, right)
                target[k, i, j, 0] = 2*now[k, i, j, 0]-old[k, i, j, 0]+step**2*(drive-2*spring)
            if now.shape[0] == 4:
                continue
            r = density[i, j, 0]
            gain = signal/r if r > 0 else 0j
            a = square_abs(before[2, i, j, 0])+square_abs(before[3, i, j, 0])
            b = square_abs(after[2, i, j, 0])+square_abs(after[3, i, j, 0])
            d_time = (b-2*r+a)/(2*step**2)
            d_bonds = difference_at(density, i, j, 0, up, down, left, right)
            increments = (chi_difference_sq(after, live, i, j, i, j) +
                          chi_difference_sq(before, live, i, j, i, j))/(2*step**2)
            bond_strain = 4*(chi_difference_sq(live, live, i, j, up, j) +
                             chi_difference_sq(live, live, i, j, down, j) +
                             chi_difference_sq(live, live, i, j, i, left) +
                             chi_difference_sq(live, live, i, j, i, right))
            bond_strain += (chi_difference_sq(live, live, i, j, up, left) +
                            chi_difference_sq(live, live, i, j, up, right) +
                            chi_difference_sq(live, live, i, j, down, left) +
                            chi_difference_sq(live, live, i, j, down, right))
            radial = (2*(signal.conjugate()*p.conjugate() -
                         live[2, i, j, 0].conjugate()*live[1, i, j, 0].conjugate())*g/361).real
            for k, drive in enumerate((d_time, d_bonds, -increments, bond_strain, -radial), 4):
                spring = difference_at(now[k], i, j, 0, up, down, left, right)
                target[k, i, j, 0] = 2*now[k, i, j, 0]-old[k, i, j, 0]+step**2*(gain*drive-2*spring)


def run(scale, cut, threads, density_balance, frozen_axial=False):
    set_num_threads(min(threads, config.NUMBA_NUM_THREADS))
    verify()
    step = 1/128
    old, now, speed, omega, receipt = prepare(scale, step, False)
    print(json.dumps({"phase": "prepared", "cut": cut, **receipt}), flush=True)
    spare = np.empty_like(now)
    area = np.empty_like(now[0])
    if frozen_axial:
        verify_frozen_axial()
        matter = now[0, :, :, 0].real.copy()
        radius_squared = abs(now[2, :, :, 0])**2
        old[:3] = spare[:3] = now[:3]
    count = 9 if density_balance else 4
    density = np.empty(area.shape, dtype=np.float64)
    channel_old = np.zeros((count, *area.shape), dtype=now.dtype)
    channel_now = np.zeros_like(channel_old)
    channel_spare = np.zeros_like(channel_old)
    offsets = np.array([0, 18, 19, 20, 32])
    patch = np.arange(-(scale//2), scale//2+1)
    weights = np.ones(len(patch))/scale
    if scale % 2 == 0:
        weights[[0, -1]] *= .5
    sample_offsets = offsets[:, None]*scale+patch
    y = now.shape[2]//2+sample_offsets
    arrivals = (39*scale+np.hypot(100*scale, sample_offsets))/speed
    records = np.zeros((1+count, *y.shape), dtype=np.complex128)
    start = time.perf_counter()
    for n in range(7015*scale+1):
        time_at_step = n*step
        window = np.maximum(1-((time_at_step-arrivals)/(7*scale))**2, 0.)**2
        weight = (step/scale)*np.exp(1j*omega*time_at_step)*window
        records[0] += weight*now[3, 170*scale, y, 0]
        records[1:] += weight*channel_now[:, 170*scale, y, 0]
        if n == 7015*scale:
            break
        if frozen_axial:
            frozen_axial_step(old[3], now[3], matter, radius_squared, step, spare[3], area)
            area *= -1
        else:
            compiled_step_into(old, now, step, spare, area)
        if density_balance:
            store_chi_density(now, density)
        advance_channels(channel_old, channel_now, channel_spare,
                         old, now, spare, area, density, cut*scale, step)
        old, now, spare = now, spare, old
        channel_old, channel_now, channel_spare = channel_now, channel_spare, channel_old
        if n % (2000*scale) == 0:
            print(json.dumps({"phase": "evolving", "scale": scale, "updates": n,
                              "seconds": time.perf_counter()-start}), flush=True)
    raw, *responses = records @ weights
    channels = responses[:4]
    residual = np.max(abs(raw-np.sum(channels, axis=0)))
    if not np.isfinite(residual) or residual > 1e-9:
        raise ArithmeticError(f"The same-history source sum did not reconstruct the screen: {residual}.")
    print(json.dumps({
        "phase": "screen", "scale": scale, "cut": cut, "offsets": offsets.tolist(),
        "wall": "frozen-axial" if frozen_axial else "live",
        "seconds": time.perf_counter()-start, "max_complex_residual": float(residual),
        "raw": [[z.real, z.imag] for z in raw],
        "sources": {name: [[z.real, z.imag] for z in channel]
                    for name, channel in zip(("interface", "matter", "restoring", "area"), channels)},
    }), flush=True)
    if density_balance:
        terms = responses[4:]
        error = np.max(abs(np.sum(terms, axis=0)-channels[1]-channels[2]))
        if not np.isfinite(error) or error > 1e-9:
            raise ArithmeticError(f"The density balance did not reconstruct the two potential drives: {error}.")
        names = ("density_time", "density_bonds", "temporal_strain", "bond_strain", "radial_area")
        print(json.dumps({
            "phase": "density", "scale": scale, "cut": cut,
            "max_complex_residual": float(error),
            "terms": {name: [[z.real, z.imag] for z in term] for name, term in zip(names, terms)},
        }), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scale", type=int, required=True)
    parser.add_argument("--cut", type=int, choices=(71, 75), default=71)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--density-balance", action="store_true")
    parser.add_argument("--frozen-axial", action="store_true",
                        help="Resolve the retarded drives of the held-axial comparison alone.")
    args = parser.parse_args()
    if args.scale < 1 or args.threads < 1:
        parser.error("Use positive scales and thread counts.")
    if args.frozen_axial and args.density_balance:
        parser.error("The radial density-balance reduction uses the live axial equation.")
    run(args.scale, args.cut, args.threads, args.density_balance, args.frozen_axial)
