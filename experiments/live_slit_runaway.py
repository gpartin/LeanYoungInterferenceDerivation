"""Extend the original V3.7 slit diagnostic past ordinary float overflow."""

import argparse
import json

import numpy as np

from live_slit_far_field import transverse_mode
from live_slit_late_arrival import prepare


def logged(a):
    a = np.asarray(a, dtype=float)
    with np.errstate(divide="ignore"):
        return np.sign(a).astype(np.int8), np.log(np.abs(a))


def neg(a):
    return -a[0], a[1]


def add(a, b):
    s, x = a
    t, y = b
    use_a = x >= y
    high = np.maximum(x, y)
    low = np.minimum(x, y)
    dominant_sign = np.where(use_a, s, t)
    mag = high.copy()
    with np.errstate(divide="ignore", invalid="ignore"):
        delta = low - high
        near = np.isfinite(high) & (delta > -36)
        close_same_sign = near & (s == t)
        close_opposite_sign = near & (s != t)
        mag[close_same_sign] += np.log1p(np.exp(delta[close_same_sign]))
        mag[close_opposite_sign] += np.log(-np.expm1(delta[close_opposite_sign]))
    valid = np.isfinite(high) & np.isfinite(mag)
    return np.where(valid, dominant_sign, 0).astype(np.int8), np.where(valid, mag, -np.inf)


def sub(a, b):
    return add(a, neg(b))


def mul(a, b):
    return a[0] * b[0], a[1] + b[1]


def power(a, n):
    s = a[0] if n % 2 else np.abs(a[0])
    return s, n * a[1]


def scale(a, b):
    return a[0] * (1 if b > 0 else -1), a[1] + np.log(abs(b))


def rolled(a, dx, dy):
    return tuple(np.roll(part, (dx, dy), axis=(0, 1)) for part in a)


def lap(a):
    rows = add(rolled(a, -1, 0), rolled(a, 1, 0))
    columns = add(rolled(a, 0, -1), rolled(a, 0, 1))
    diagonals = add(add(rolled(a, -1, -1), rolled(a, -1, 1)),
                    add(rolled(a, 1, -1), rolled(a, 1, 1)))
    return sub(sub(scale(a, 20), scale(add(rows, columns), 4)), diagonals)


def force_terms(current):
    p, b, r, v = current
    matter = add(power(p, 2), power(b, 2))
    radius = add(power(r, 2), power(v, 2))
    area_gradient = lap(sub(mul(r, b), mul(v, p)))
    density_nonlinearity = scale(power(sub(radius, logged(361)), 5), 3 / 19**8)
    sigma = add(matter, radius)
    radial = mul(density_nonlinearity, v)
    density = mul(matter, v)
    area = scale(mul(p, area_gradient), -2 / 361)
    spring = scale(lap(v), 2)
    forces = (
        sub(mul(sigma, p), scale(mul(v, area_gradient), 2 / 361)),
        add(mul(sigma, b), scale(mul(r, area_gradient), 2 / 361)),
        add(add(mul(add(matter, density_nonlinearity), r), scale(lap(r), 2)),
            scale(mul(b, area_gradient), 2 / 361)),
        add(add(radial, density), add(area, spring)),
    )
    return forces, (radial, density, area, spring)


def advance(previous, current, drives, record_area_removed, early):
    forces, (radial, density, area, _) = force_terms(current)
    updated = [sub(sub(scale(q, 2), old), scale(force, 1 / 256))
               for old, q, force in zip(previous, current, forces, strict=True)]
    if not record_area_removed:
        return updated, drives
    # Observation decomposition only. The actual live update above is used in all shots.
    force = add(add(radial, density), area) if early else add(radial, density)
    contrast = sub(tuple(part[..., :-1] for part in force),
                   tuple(part[..., -1:] for part in force))
    old, q = drives
    new = sub(sub(scale(q, 2), old), scale(add(scale(lap(q), 2), contrast), 1 / 256))
    return updated, (q, new)


def sample(field, iz, ix, matched):
    result = tuple(part[iz, ix] for part in field)
    if not matched:
        result = sub(tuple(part[:-1] for part in result), tuple(part[-1:] for part in result))
    return result


def summarize(samples, omega):
    if not samples:
        raise ValueError("The chosen window is missing a sample.")
    # Rotate the original signed field into quadratures, then form the
    # amplitude in logarithmic units. No peak renormalization enters the update.
    total = []
    for phase in (np.cos, np.sin):
        q = logged(np.zeros(3))
        for n, x in samples:
            tap = float(phase(omega * n / 16))
            if tap:
                q = add(q, scale(x, tap))
        total.append(q)
    log_power = add(power(total[0], 2), power(total[1], 2))[1]
    denominator = np.logaddexp(log_power[1], log_power[2])
    amplitude = log_power[0] / (2 * np.log(10))
    gap = None
    if np.isfinite(log_power[0]) and np.isfinite(denominator):
        difference = log_power[0] - denominator
        ulp_margin = 64 * max(abs(np.spacing(log_power[0])), abs(np.spacing(denominator)))
        if abs(difference) > ulp_margin:
            gap = float(difference / np.log(10))
    return {
        "log10_abs_both_tone": float(amplitude) if np.isfinite(amplitude) else None,
        "log10_over_single_controls": gap,
    }


def run(depths, area_removed, margin):
    k = 2 * np.pi / 9
    h = 1 / 16
    omega = 2 * np.arcsin(h * np.sqrt(24 * (1 - np.cos(k))) / 2) / h
    speed = 12 * h * np.sin(k) / np.sin(omega * h)
    targets = {}
    for z in depths:
        lateral = np.arange(z + 1)
        phase = 24 * transverse_mode(k, lateral / (z - 1))
        dark = int(np.argmin(abs(phase - np.pi)))
        for offset in (0, dark, 2 * dark):
            center = round(1 + np.hypot(offset, z) / (h * speed))
            targets[(z, offset)] = (center, [], [])
    last = max(center for center, _, _ in targets.values()) + 2
    half = last + margin + max(depths)
    offsets = np.arange(-half, half + 1)
    a, b = prepare(offsets[:, None], offsets[None, :], full_controls=True)
    previous = [logged(q) for q in a]
    current = [logged(q) for q in b]
    zero = logged(np.zeros((*b.shape[1:-1], 3)))
    diagnostic = (zero, zero)
    for n in range(1, last + 1):
        for (z, x), (center, raw, residual) in targets.items():
            if abs(n - center) <= 2:
                raw.append((n, sample(current[3], half + z, half + x, matched=False)))
                if area_removed:
                    residual.append((n, sample(diagnostic[1], half + z, half + x, matched=True)))
        if n < last:
            updated, diagnostic = advance(previous, current, diagnostic, area_removed, early=n <= 5)
            previous, current = current, updated
    results = []
    for (z, x), (n, raw, residual) in targets.items():
        result = {"depth": z, "baseline": x, "layer": n, "raw": summarize(raw, omega)}
        if area_removed:
            result["without_late_area"] = summarize(residual, omega)
        results.append(result)
    return results


def check_edge():
    """Cross-check the high-exponent observations against the MP checkpoints."""
    half = 31
    depth = np.arange(-half + 5, half + 6)[:, None]
    baseline = np.arange(-half - 18, half - 17)[None, :]
    a, b = prepare(depth, baseline, full_controls=True)
    previous = [logged(q) for q in a]
    current = [logged(q) for q in b]
    zero = logged(np.zeros((*b.shape[1:-1], 3)))
    diagnostic = zero, zero
    observations = []
    for n in range(1, 30):
        if n in (9, 10, 11):
            _, terms = force_terms(current)
            iz = 2 + half - 5
            logs = [float(term[1][iz, half, 0] / np.log(10)) for term in terms]
            observations.append({"layer": n, "depth": 2,
                                 "log10_abs_force": dict(zip(("well", "matter", "area", "spring"), logs))})
        if n in (10, 19, 29):
            z = {10: 2, 19: 4, 29: 6}[n]
            raw = sample(current[3], z + half - 5, half, matched=False)
            rest = sample(diagnostic[1], z + half - 5, half, matched=True)
            observations.append({"layer": n, "depth": z, "sign": int(raw[0][0]),
                                 "log10_abs_contrast": float(raw[1][0] / np.log(10)),
                                 "log10_without_late_area": float(rest[1][0] / np.log(10))})
        nxt, diagnostic = advance(previous, current, diagnostic, True, n <= 5)
        previous, current = current, nxt
    return observations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depths", type=int, nargs="+", default=(12, 20))
    parser.add_argument("--area-readout", action="store_true")
    parser.add_argument("--margin", type=int, default=4)
    parser.add_argument("--edge-check", action="store_true")
    args = parser.parse_args()
    if min(args.depths) < 2:
        parser.error("Screen depths must be at least 2.")
    result = check_edge() if args.edge_check else run(args.depths, args.area_readout, args.margin)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
