"""Compare three double-slit wall preparations with a matched local screen."""

import argparse
import json
from functools import lru_cache

import numpy as np
from scipy.ndimage import convolve
from scipy.sparse import diags, eye, kron
from scipy.sparse.linalg import spsolve

from live_slit_controls import c19_difference, step, verify_native_step, verify_projected_stencil
from live_slit_far_field import transverse_mode


DEPTHS = (40, 70, 100)
WALL = 60
LAUNCH = 31
WIDTH = 5
HALF_SEPARATION = 12
WAVELENGTH = 9
BASE_SHAPE = (246, 224)
STEPS = {"frozen": 1/64, "refined": 1/256, "balanced": 1/64}
KERNEL = np.array([[-1., -4., -1.], [-4., 20., -4.], [-1., -4., -1.]])


def projected_difference(field):
    axes = (0, 1)
    return convolve(field, KERNEL, mode="wrap", axes=axes)


@lru_cache(maxsize=2)
def sheet_matrix(shape):
    """The full periodic projected C19 spring on two coordinate axes."""
    def neighbor_sum(side):
        return diags([np.ones(side - 1), np.ones(side - 1), [1.], [1.]],
                     [-1, 1, -side + 1, side - 1], shape=(side, side), format="csr")

    nx, ny = shape
    x, y = neighbor_sum(nx), neighbor_sum(ny)
    return (20*eye(nx*ny, format="csr") - 4*kron(x, eye(ny), format="csr")
            - 4*kron(eye(nx), y, format="csr") - kron(x, y, format="csr"))


def well(radius_sq):
    return 3*(radius_sq - 361)**5 / 19**8


def balance_chi(matter):
    """Solve the static axial chi equation on the actual one-plane wall."""
    lap = sheet_matrix(matter.shape)
    p2 = matter.ravel()**2
    radius = 19*np.sqrt(1 - (p2/1083)**(1/5))

    def residual(r):
        return 2*(lap @ r) + (p2 + well(r*r))*r

    for iterations in range(35):
        force = residual(radius)
        error = float(np.max(np.abs(force)))
        if error <= 1e-9:
            return radius.reshape(matter.shape), iterations, error
        r2 = radius*radius
        jac = p2 + 3*(r2 - 361)**4 * (11*r2 - 361)/19**8
        direction = spsolve(2*lap + diags(jac, format="csr"), force)
        for j in range(18):
            trial = radius - (0.5**j)*direction
            if np.all(trial > 0) and np.max(np.abs(residual(trial))) < error:
                radius = trial
                break
        else:
            raise ValueError("The static wall solver could not reduce its force residual.")
    raise ValueError("The static wall solver did not reach its force tolerance.")


def material_masks(shape):
    x, y = np.indices(shape, sparse=True)
    center = shape[1] // 2
    left = np.abs(y - center + HALF_SEPARATION) <= WIDTH
    right = np.abs(y - center - HALF_SEPARATION) <= WIDTH
    plane = np.broadcast_to(x == WALL, shape)
    return np.stack((plane & ~(left | right), plane & ~left, plane & ~right, plane), axis=-1)


def packet_geometry(step_size):
    k = 2*np.pi / WAVELENGTH
    omega = 2*np.arcsin(step_size*np.sqrt(24*(1 - np.cos(k)))/2) / step_size
    speed = 12*step_size*np.sin(k) / np.sin(omega*step_size)
    return k, omega, speed


def prepare(case, shape, step_size, amplitude, setup, geometry, launch):
    material = material_masks(shape)
    p = 22.*material
    r = np.where(material, 15., 19.)
    receipt = None
    if case == "balanced" and setup == "equilibrium":
        solved = [balance_chi(p[..., shot]) for shot in (0, 1, 3)]
        both, left, solid = (item[0] for item in solved)
        mirror = (-np.arange(shape[1])) % shape[1]
        r = np.stack((both, left, left[:, mirror], solid), axis=-1)
        residual = 2*projected_difference(r) + (p*p + well(r*r))*r
        receipt = {
            "newton_iterations_both_left_solid": [item[1] for item in solved],
            "max_dark_chi_force": float(np.max(np.abs(residual))),
            "material_chi_range": [float(r[material].min()), float(r[material].max())],
        }
    elif case == "balanced":
        r = 19*np.sqrt(1 - (p*p/1083)**(1/5))
        receipt = {
            "max_dark_chi_force": float(np.max(np.abs(2*projected_difference(r) + (p*p + well(r*r))*r))),
            "material_chi_range": [float(r[material].min()), float(r[material].max())],
        }

    k, _, speed = geometry
    x = np.arange(shape[0])[:, None, None]

    def packet(t):
        d = x - LAUNCH - speed*t
        envelope = np.maximum(1 - (d/19)**2, 0)**4
        return amplitude*envelope*np.cos(k*d)

    if launch == "original":
        current_signal = np.broadcast_to(np.where(x == WALL-1, amplitude, 0.), r.shape).copy()
        previous_signal = (1 - 16*step_size)*current_signal
    else:
        previous_signal = np.broadcast_to(packet(-step_size), r.shape).copy()
        current_signal = np.broadcast_to(packet(0), r.shape).copy()
    assert not np.any(previous_signal[WALL:]) and not np.any(current_signal[WALL:])
    if case == "frozen":
        return previous_signal, current_signal, (p, r), receipt

    current = np.zeros((4, *r.shape), dtype=complex if case == "balanced" else float)
    current[0], current[2], current[3] = p, r, current_signal
    previous = current.copy()
    previous[3] = previous_signal
    if case == "balanced":
        phase_real = 1 - step_size**2*(p*p + r*r)/2
        previous[0] *= phase_real - 1j*np.sqrt(1 - phase_real**2)
    else:
        previous[0] -= step_size*176*material
    return previous, current, None, receipt


def frozen_step(previous, signal, dt, background, difference=projected_difference):
    """V3.7 transverse force on held axial fields and held matter."""
    p, r = background
    local = (p*p + well(r*r + signal*signal))*signal
    gradient = local + 2*difference(signal) + (2/361)*p*difference(p*signal)
    return 2*signal - previous - dt*dt*gradient


def read_screens(records, depths, transverse, k):
    raw_both, raw_left, raw_right, solid = np.moveaxis(records, 2, 0)
    total, left, right = raw_both - solid, raw_left - solid, raw_right - solid
    predicted_phase = 2*HALF_SEPARATION*transverse_mode(k, transverse[None, :]/depths[:, None])
    predicted = 1 + np.cos(predicted_phase)
    single_power = np.abs(left)**2 + np.abs(right)**2
    raw_single = np.abs(raw_left)**2 + np.abs(raw_right)**2
    intensity = np.abs(total)**2 / np.maximum(single_power, 1e-24)
    raw_intensity = np.abs(raw_both)**2 / np.maximum(raw_single, 1e-24)
    mid = len(transverse) // 2
    rows = []
    for i, z in enumerate(depths):
        use = single_power[i] > 0.1*np.max(single_power[i])
        if np.count_nonzero(use) < 3:
            rows.append({"depth": int(z), "resolved": False})
            continue
        dark = mid + int(np.argmin(np.abs(predicted_phase[i, mid:] - np.pi)))
        rows.append({
            "depth": int(z),
            "center": float(intensity[i, mid]),
            "dark": float(intensity[i, dark]),
            "dark_target": float(predicted[i, dark]),
            "raw_center": float(raw_intensity[i, mid]),
            "raw_dark": float(raw_intensity[i, dark]),
            "shape_rms": float(np.sqrt(np.mean((intensity[i, use] - predicted[i, use])**2))),
            "raw_shape_rms": float(np.sqrt(np.mean((raw_intensity[i, use] - predicted[i, use])**2))),
            "matched_nonadditivity": float(np.linalg.norm(total[i]-left[i]-right[i])/np.linalg.norm(total[i])),
            "sealed_leakage": float(np.linalg.norm(solid[i])/np.linalg.norm(raw_both[i])),
            "peak_contrast_tone": float(np.max(np.abs(total[i]))),
        })
    return rows


def run(case, step_size, amplitude, setup, pad, depths=DEPTHS, launch="carrier"):
    shape = (BASE_SHAPE[0]+2*pad, BASE_SHAPE[1]+2*pad)
    depths = np.asarray(depths)
    transverse = np.arange(-60, 61)
    geometry = packet_geometry(step_size)
    k, omega, speed = geometry
    previous, current, background, receipt = prepare(case, shape, step_size, amplitude, setup, geometry, launch)
    center = shape[1] // 2
    source_distance = 1 if launch == "original" else WALL-LAUNCH
    arrival = (source_distance + np.hypot(depths[:, None], transverse[None, :])) / speed
    records = np.zeros((*arrival.shape, 4), dtype=complex)
    screen_z = WALL+depths[:, None]
    screen_y = center+transverse[None, :]
    maximum = 0.
    result = {
        "case": case, "launch": launch, "step": step_size, "amplitude": amplitude, "shape": shape,
        "balanced_setup": setup if case == "balanced" else None, "balance": receipt,
    }
    n_end = round((np.max(arrival)+7)/step_size)
    for n in range(n_end+1):
        t = n*step_size
        signal = current if background is not None else current[3]
        peak = float(np.max(np.abs(current)))
        if not np.isfinite(peak) or peak > 100:
            return dict(result, bounded=False, stop_time=t, peak=peak if np.isfinite(peak) else None)
        maximum = max(maximum, peak)
        weights = np.maximum(1 - ((t-arrival)/7)**2, 0)**2
        observed = signal[screen_z, screen_y]
        records += step_size*weights[..., None]*np.exp(1j*omega*t)*observed
        if n == n_end:
            break
        if background is not None:
            future = frozen_step(previous, current, step_size, background)
        else:
            future = step(previous, current, step_size, difference=projected_difference)
        previous, current = current, future
    return dict(result, bounded=True, stop_time=n_end*step_size, peak=maximum,
                screens=read_screens(records, depths, transverse, k))


def verify_numerics():
    verify_projected_stencil()
    verify_native_step()
    rng = np.random.default_rng(37)
    u = rng.normal(size=(8, 9, 4)) + 1j*rng.normal(size=(8, 9, 4))
    np.testing.assert_allclose(c19_difference(u), projected_difference(u), rtol=1e-13, atol=1e-13)
    f = u[..., 0].real.copy()
    np.testing.assert_allclose((sheet_matrix(f.shape) @ f.ravel()).reshape(f.shape),
                               projected_difference(f), rtol=1e-13, atol=1e-13)
    rng_field = rng.normal(size=(4, 8, 9, 4))
    np.testing.assert_allclose(step(rng_field, rng_field, 1/64),
        step(rng_field, rng_field, 1/64, difference=projected_difference), rtol=1e-13, atol=1e-13)
    p, r, v = rng_field[0], rng_field[2]+19, rng_field[3]*0.05
    zero = np.zeros_like(v)
    fields = np.stack((p, zero, r, v))
    np.testing.assert_allclose(step(fields, fields, 1/64)[3],
        frozen_step(v, v, 1/64, (p, r)), rtol=1e-13, atol=1e-13)

    dt = 1/64
    matter = np.zeros((24, 26))
    matter[8, :8] = matter[8, 15:] = 22.
    radius, _, force = balance_chi(matter)
    assert force <= 1e-9
    zero = np.zeros_like(matter)
    current = np.stack((matter, zero, radius, zero)).astype(complex)
    previous = current.copy()
    cosine = 1 - dt**2*(matter**2 + radius**2)/2
    previous[0] *= cosine - 1j*np.sqrt(1 - cosine**2)
    for _ in range(12):
        previous, current = current, step(previous, current, dt, difference=projected_difference)
    np.testing.assert_allclose(current[2], radius, rtol=0, atol=1e-10)
    np.testing.assert_allclose(np.abs(current[0]), matter, rtol=0, atol=1e-10)
    np.testing.assert_array_equal(current[1], zero)
    np.testing.assert_array_equal(current[3], zero)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=tuple(STEPS))
    parser.add_argument("--step", type=float)
    parser.add_argument("--amplitude", type=float)
    parser.add_argument("--launch", choices=("carrier", "original"), default="carrier")
    parser.add_argument("--setup", choices=("equilibrium", "bulk"), default="equilibrium")
    parser.add_argument("--pad", type=int, default=0)
    parser.add_argument("--depths", type=int, nargs="+", default=DEPTHS)
    args = parser.parse_args()
    dt = args.step if args.step is not None else STEPS[args.case]
    amplitude = args.amplitude if args.amplitude is not None else (1 if args.launch == "original" else 0.05)
    if not 0 < dt <= 1/16 or amplitude <= 0 or args.pad < 0 or not all(
        0 < z < BASE_SHAPE[0]+2*args.pad-WALL for z in args.depths
    ):
        parser.error("Provide a step in (0, 1/16], positive amplitude and interior screen depths.")
    verify_numerics()
    print(json.dumps(run(args.case, dt, amplitude, args.setup, args.pad, args.depths, args.launch), indent=2))


if __name__ == "__main__":
    main()
