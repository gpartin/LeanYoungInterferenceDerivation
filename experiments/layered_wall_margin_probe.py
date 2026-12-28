"""Numerical power-margin adjoint on the single illuminated V3.7 history."""

import json

import numpy as np

from layered_wall_adjoint_probe import back_step, compiled_step, initial_flight, verify


OFFSETS = (0, 18, 19, 20)
MARGINS = np.array([
    [1/50, 0, -1, 0],
    [0, 1, -1, 0],
    [0, 0, -1, 1],
])


def compensated_add(value, carry, change):
    adjustment = change - carry
    updated = value + adjustment
    return updated, (updated - value) - adjustment


def run():
    old, current, dt, detector_y, demod, wall, radius, cosine, sine, _ = initial_flight(OFFSETS)
    checkpoint = {}
    compensated = current
    increment = current - old
    position_carry = np.zeros_like(current)
    increment_carry = np.zeros_like(current)
    ordinary_tones = np.zeros(len(OFFSETS), dtype=complex)
    compensated_tones = np.zeros_like(ordinary_tones)
    largest_gap = np.zeros(4)
    for n, row in enumerate(demod):
        ordinary_tones += row * current[3, 170, detector_y, 0]
        compensated_tones += row * compensated[3, 170, detector_y, 0]
        largest_gap = np.maximum(largest_gap, np.max(abs(current - compensated), axis=(1, 2, 3)))
        future = compiled_step(old, current, dt)
        if n % 1024 == 0:
            checkpoint[n] = (current, future)
        if n + 1 == len(demod):
            break
        # Passing 2*q as the old layer isolates the native kick with no
        # subtraction of nearly equal positions in evaluating the force.
        kick = compiled_step(2 * compensated, compensated, dt)
        increment, increment_carry = compensated_add(increment, increment_carry, kick)
        compensated, position_carry = compensated_add(compensated, position_carry, increment)
        old, current = current, future
    measured = MARGINS @ abs(ordinary_tones)**2
    print(json.dumps({
        "phase": "forward", "updates": len(demod) - 1, "offsets": OFFSETS,
        "tone_amplitudes": abs(ordinary_tones).tolist(), "raw_power_margins": measured.tolist(),
        "compensated_tone_change": abs(compensated_tones - ordinary_tones).tolist(),
        "max_full_flight_component_gap": largest_gap.tolist(),
    }), flush=True)

    z_now = np.zeros((4, *radius.shape, len(MARGINS)), dtype=complex)
    z_future = np.zeros_like(z_now)
    weights = np.zeros(len(MARGINS))
    peaks = np.zeros_like(weights)
    checkpoint_gap = 0.
    for n in reversed(range(len(demod))):
        if n in checkpoint:
            saved, saved_future = checkpoint[n]
            checkpoint_gap = max(checkpoint_gap, float(np.max(abs(saved-current))),
                                 float(np.max(abs(saved_future-future))))
            current, future = saved, saved_future
        absolute = np.sum(abs(z_now.real) + abs(z_now.imag), axis=(0, 1, 2))
        weights += absolute
        peaks = np.maximum(peaks, absolute)
        z_old = back_step(z_future, z_now, current, dt)
        loads = 2 * MARGINS * ordinary_tones * demod[n].conjugate()
        for coordinate, column in zip(detector_y, loads.T):
            z_old[3, 170, coordinate, :] += column
        z_future, z_now = z_now, z_old
        future, current = current, compiled_step(future, current, dt)
        if n and n % 2048 == 0:
            print(json.dumps({"phase": "backward", "remaining": n}), flush=True)
    rotation_derivative = np.zeros_like(radius, dtype=complex)
    occupied = wall > 0
    dcosine = -dt**2 * radius[occupied]
    rotation_derivative[occupied] = wall[occupied] * dcosine * (1 + 1j*cosine[occupied]/sine[occupied])
    common_seed = z_now[2].real - z_future[2].real
    common_seed -= (z_future[0].conjugate() * rotation_derivative[..., None]).real
    # Relative error weight per real coordinate of the force, including dt^2.
    print(json.dumps({
        "phase": "complete",
        "signed_margin_defect_l1_weights": weights.tolist(),
        "signed_margin_defect_peak_weights": peaks.tolist(),
        "common_axial_seed_weights": np.sum(abs(common_seed), axis=(0, 1)).tolist(),
        "equal_share_per_step_defect_allowance": (measured / (2 * weights)).tolist(),
        "checkpoint_reconstruction_gap": checkpoint_gap,
    }), flush=True)


if __name__ == "__main__":
    verify()
    run()
