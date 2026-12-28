"""Read the exact slit preparation near the late arrival and split its drive."""

import argparse
import json

import numpy as np

from live_slit_controls import c19_difference, step
from live_slit_far_field import transverse_mode


def prepare(depth, baseline, full_controls):
    """One native transverse launch, with matched material-only aperture cuts."""
    material = np.broadcast_to(depth == 1, (depth.size, baseline.size))
    left = np.abs(baseline + 12) <= 5
    right = np.abs(baseline - 12) <= 5
    if full_controls:
        walls = (material & ~(left | right), material & ~left, material & ~right, material)
    else:
        walls = (material & ~(left | right), material)
    wall = np.stack(walls, axis=-1)
    current = np.zeros((4, *material.shape, len(walls)), dtype=int)
    current[0] = 22 * wall
    current[2] = np.where(wall, 15, 19)
    current[3] = (depth == 0)[..., None]
    previous = current.copy()
    previous[0] //= 2
    previous[3] = 0
    return previous, current


def unresolved_record(digits):
    """Use arbitrary exponents to inspect the full record through layer 29."""
    import mpmath as mp

    mp.mp.dps = digits
    half = 31
    depth = np.arange(-half + 5, half + 6)[:, None]
    baseline = np.arange(-half - 18, half - 17)[None, :]
    previous, current = prepare(depth, baseline, full_controls=False)
    to_mpf = np.frompyfunc(mp.mpf, 1, 1)
    previous, current = to_mpf(previous.astype(object)), to_mpf(current.astype(object))
    h = mp.mpf(1) / 16
    stations = {10: 2, 19: 4, 29: 6}
    samples = []
    for n in range(1, max(stations) + 1):
        if n in stations:
            z = stations[n]
            opened, sealed = current[3, z + half - 5, half]
            contrast = opened - sealed
            samples.append({
                "layer": n, "depth": z, "sign": int(mp.sign(contrast)),
                "log10_abs_contrast": mp.nstr(mp.log10(abs(contrast)), 12),
                "log10_abs_sealed": mp.nstr(mp.log10(abs(sealed)), 12),
            })
        if n < max(stations):
            previous, current = current, step(previous, current, h)
    return {"digits": digits, "screens": samples}


def spring_step(previous, current, h):
    return 2 * current - previous - 2 * h**2 * c19_difference(current)


def early_record(scale):
    """Propagate only the computed early term of the exact source split."""
    h = 1 / 16
    height, width = 288 * scale, 368 * scale
    origin = 40
    depth = np.arange(height)[:, None] - origin
    baseline = np.arange(width)[None, :] - width // 2
    previous, current = prepare(depth, baseline, full_controls=True)
    drive = []
    for _ in range(5):
        future = step(previous, current, h)
        residual = future[3] - spring_step(previous[3], current[3], h)
        drive.append(residual[..., :3] - residual[..., 3:])
        previous, current = current, future

    previous = np.zeros((height, width, 3))
    current = previous.copy()
    k = 2 * np.pi / 9
    omega = 2 * np.arcsin(h * np.sqrt(24 * (1 - np.cos(k))) / 2) / h
    speed = 12 * h * np.sin(k) / np.sin(omega * h)
    stations = np.array([25, 45, 70, 100])
    lateral = np.arange(-54, 55)
    arrival = np.hypot(stations[:, None] - 1, lateral[None, :]) / speed
    records = np.zeros((*arrival.shape, 3), complex)
    for n in range(round((arrival.max() + 9) / h) + 1):
        t = (n + 1) * h
        weight = np.maximum(1 - ((t - arrival) / 8) ** 2, 0) ** 2
        screen = current[origin + stations[:, None], width // 2 + lateral[None, :]]
        records += h * weight[..., None] * np.exp(1j * omega * t) * screen
        future = spring_step(previous, current, h)
        if n < len(drive):
            future += drive[n]
        previous, current = current, future

    both, left, right = np.moveaxis(records, 2, 0)
    power = np.abs(left)**2 + np.abs(right)**2
    observed = np.abs(both)**2 / np.maximum(power, 1e-80)
    phase = 24 * transverse_mode(k, lateral[None, :] / (stations[:, None] - 1))
    expected = 1 + np.cos(phase)
    center = len(lateral) // 2
    screens = []
    for i, z in enumerate(stations):
        used = power[i] > 0.1 * np.max(power[i])
        dark = center + np.argmin(np.abs(phase[i, center:] - np.pi))
        screens.append({
            "depth": int(z),
            "peak_amplitude": float(np.max(np.abs(both[i]))),
            "center_intensity": float(observed[i, center]),
            "first_dark_intensity": float(observed[i, dark]),
            "first_dark_target": float(expected[i, dark]),
            "rms_shape_error": float(np.sqrt(np.mean((observed[i, used] - expected[i, used])**2))),
            "relative_additivity_error": float(np.linalg.norm(both[i] - left[i] - right[i])
                                               / np.linalg.norm(both[i])),
        })
    return {"box_scale": scale, "screens": screens}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("full", "early"))
    parser.add_argument("--digits", type=int, default=30)
    parser.add_argument("--box-scale", type=int, choices=(1, 2), default=1)
    options = parser.parse_args()
    result = unresolved_record(options.digits) if options.mode == "full" else early_record(options.box_scale)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
