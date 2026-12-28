"""Numerical transmission controls for a freely evolving V3.7 double slit.

The preparation is invariant along the slit length. Every time layer is
computed by the projected 3D C19 stencil, with both fields live. This tool
does not certify the numerical results in Lean.
"""

import argparse
import itertools
import json

import numpy as np


def c19_difference(field):
    """C19 difference on data invariant along the unused spatial axis."""
    result = np.zeros_like(field)
    for axis, shift in itertools.product((0, 1), (-1, 1)):
        result += 4 * (field - np.roll(field, shift, axis=axis))
    for dx, dy in itertools.product((-1, 1), repeat=2):
        result += field - np.roll(field, (dx, dy), axis=(0, 1))
    return result


def step(previous, current, time_step, *, difference=c19_difference):
    """Exact V3.7 update formula evaluated in floating-point arithmetic."""
    p, q, u, v = current
    matter_density = np.abs(p) ** 2 + np.abs(q) ** 2
    chi_density = np.abs(u) ** 2 + np.abs(v) ** 2
    area_difference = difference(u * q - v * p)
    matter_factor = matter_density + chi_density
    chi_factor = matter_density + 3 * (chi_density - 361) ** 5 / 19**8
    gradient = np.stack((
        matter_factor * p - 2 * v.conj() * area_difference / 361,
        matter_factor * q + 2 * u.conj() * area_difference / 361,
        chi_factor * u + 2 * difference(u) + 2 * q.conj() * area_difference / 361,
        chi_factor * v + 2 * difference(v) - 2 * p.conj() * area_difference / 361,
    ))
    return 2 * current - previous - time_step**2 * gradient


def verify_projected_stencil():
    """Check the projected weights by enumerating the 3D stencil independently."""
    plane = np.arange(35, dtype=float).reshape(7, 5) ** 2
    volume = np.repeat(plane[:, :, None], 4, axis=2)
    difference = np.zeros_like(volume)
    for offset in itertools.product((-1, 0, 1), repeat=3):
        active_axes = sum(part != 0 for part in offset)
        if active_axes in (1, 2):
            difference += (3 - active_axes) * (
                volume - np.roll(volume, offset, axis=(0, 1, 2))
            )
    np.testing.assert_array_equal(difference[:, :, 0], c19_difference(plane))


def verify_native_step():
    """Compare the reduced step with the complete three-component C19 force."""
    rng = np.random.default_rng(20261227)
    previous = rng.normal(size=(4, 5, 6)) + 1j * rng.normal(size=(4, 5, 6))
    current = rng.normal(size=previous.shape) + 1j * rng.normal(size=previous.shape)
    h = 0.025

    def vectors(layer, start):
        a = layer[start]
        b = layer[start + 1]
        field = np.stack((a, b, np.zeros_like(a)), axis=-1)
        return np.repeat(field[:, :, None, :], 4, axis=2)

    def direct_difference(field):
        result = np.zeros_like(field)
        for offset in itertools.product((-1, 0, 1), repeat=3):
            active = sum(value != 0 for value in offset)
            if active in (1, 2):
                result += (3 - active) * (field - np.roll(field, offset, axis=(0, 1, 2)))
        return result

    p, c = vectors(current, 0), vectors(current, 2)
    p2 = np.sum(np.abs(p) ** 2, axis=-1, keepdims=True)
    c2 = np.sum(np.abs(c) ** 2, axis=-1, keepdims=True)
    g = direct_difference(np.cross(c, p))
    fp = (p2 + c2) * p + (2 / 361) * np.cross(g, c.conj())
    fc = (p2 + 3 * (c2 - 361) ** 5 / 19**8) * c + 2 * direct_difference(c)
    fc += (2 / 361) * np.cross(p.conj(), g)
    p_next = 2 * p - vectors(previous, 0) - h**2 * fp
    c_next = 2 * c - vectors(previous, 2) - h**2 * fc
    expected = np.stack((p_next[:, :, 0, 0], p_next[:, :, 0, 1],
                         c_next[:, :, 0, 0], c_next[:, :, 0, 1]))
    np.testing.assert_allclose(step(previous, current, h), expected, atol=2e-15, rtol=2e-15)


def run(time_step, width=2, matter=24.0):
    """Run both open, each individually open, solid, and free preparations."""
    nx, ny = 132, 92
    x, y = np.indices((nx, ny), sparse=True)
    origin, wall = 31, 55
    center = ny // 2
    centers = (center - 10, center + 10)
    left = np.abs(y - centers[0]) <= 3
    right = np.abs(y - centers[1]) <= 3
    blocked = (x >= wall) & (x < wall + width) & (y >= 0)
    material = np.stack((
        blocked & ~(left | right), blocked & ~left, blocked & ~right,
        blocked, np.zeros_like(blocked),
    ), axis=-1)

    # Use the bulk balance |Psi|² + W'(|chi|²) = 0 in the wall interior.
    radius = 19 * np.sqrt(1 - (matter**2 / 1083) ** (1 / 5))
    current = np.zeros((4, nx, ny, 5), dtype=complex)
    current[0] = np.where(material, matter, 0)
    current[2] = np.where(material, radius, 19)
    previous = current.copy()
    phase_real = 1 - time_step**2 * (matter**2 + radius**2) / 2
    previous[0] *= phase_real - 1j * np.sqrt(1 - phase_real**2)

    speed = np.sqrt(12)

    def incident(t):
        distance = x - origin - speed * t
        envelope = np.maximum(1 - (distance / 15) ** 2, 0) ** 4
        width_profile = np.exp(-((y - center) / 24) ** 8)
        return 0.05 * envelope * width_profile * np.cos(2 * np.pi * distance / 9)

    previous[3] = incident(-time_step)[..., None]
    current[3] = incident(0)[..., None]
    assert not np.any(previous[3, wall:]) and not np.any(current[3, wall:])

    distances = (3, 7, 11)
    positions = [wall + width + distance for distance in distances]
    readings = np.zeros((len(positions), ny, 5))
    max_field = 0.0
    for tick in range(round(17 / time_step) + 1):
        t = tick * time_step
        for index, position in enumerate(positions):
            arrival = (position - origin) / speed
            if arrival - 4 <= t <= arrival + 2:
                readings[index] += time_step * np.abs(current[3, position]) ** 2
        peak = float(np.max(np.abs(current)))
        if not np.isfinite(peak) or peak > 100:
            raise ValueError("The material preparation did not stay bounded in this run.")
        max_field = max(max_field, peak)
        previous, current = current, step(previous, current, time_step)

    results = []
    for distance, plane in zip(distances, readings, strict=True):
        left_read, right_read = [np.mean(plane[c - 2:c + 3], axis=0) for c in centers]
        results.append({
            "distance_behind_wall": distance,
            "both_open": [float(left_read[0]), float(right_read[0])],
            "both_open_over_filled_at_same_opening": [
                float(left_read[0] / left_read[2]), float(right_read[0] / right_read[1]),
            ],
            "both_open_over_solid": [
                float(left_read[0] / left_read[3]), float(right_read[0] / right_read[3]),
            ],
            "both_open_over_free": [
                float(left_read[0] / left_read[4]), float(right_read[0] / right_read[4]),
            ],
            "middle_over_left_opening": float(np.mean(plane[center - 2:center + 3, 0]) / left_read[0]),
        })
    return {"step": time_step, "maximum_field": max_field, "detectors": results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--step", type=float, default=0.025)
    arguments = parser.parse_args()
    verify_projected_stencil()
    verify_native_step()
    print(json.dumps(run(arguments.step), indent=2))


if __name__ == "__main__":
    main()
