"""Coordinate-screen diagnostics for one incident pulse under the V3.7 update."""

import argparse
import json

import numpy as np

from live_slit_controls import step


def original_controls(time_step, duration):
    """Repeat the exact proof inputs and controls, including a no-launch wall."""
    x, y = np.indices((152, 112), sparse=True)
    blocked = (x == 52) & (y >= 0)
    apertures = (np.abs(y - 44) <= 5) | (np.abs(y - 68) <= 5)
    material = np.stack((blocked & ~apertures, blocked & ~apertures,
                         blocked, np.zeros_like(blocked)), axis=-1)
    current = np.zeros((4, 152, 112, 4))
    current[0] = 22 * material
    current[2] = np.where(material, 15, 19)
    current[3] = np.broadcast_to(x == 51, (152, 112))[..., None] * np.array([1, 0, 1, 1])
    previous = current.copy()
    # Keep the forward differences per unit time fixed when reducing the step.
    previous[0] -= time_step * 176 * material
    previous[3] -= time_step * 16 * current[3]
    outcomes = [None] * 4
    for index in range(round(duration / time_step) + 1):
        peaks = np.max(np.abs(current), axis=(0, 1, 2))
        for shot, peak in enumerate(peaks):
            if outcomes[shot] is None and (not np.isfinite(peak) or peak > 1e6):
                component, depth, baseline = np.unravel_index(
                    np.argmax(np.abs(current[..., shot])), current.shape[:-1]
                )
                outcomes[shot] = {
                    "time": index * time_step, "layer": index + 1,
                    "peak": float(peak) if np.isfinite(peak) else None,
                    "component": int(component), "depth": int(depth - 51),
                    "baseline": int(baseline - 56),
                }
        if all(result is not None for result in outcomes):
            break
        with np.errstate(over="ignore", invalid="ignore"):
            previous, current = current, step(previous, current, time_step)
    return dict(zip(("both_open", "no_incident", "solid", "no_wall"), outcomes, strict=True))


def transverse_mode(k, slope):
    """Find the mode whose C19 group velocity points along the screen ray."""
    level = 12 * (1 - np.cos(k))
    lower = np.zeros_like(slope)
    upper = np.full_like(slope, k)
    for _ in range(45):
        m = (lower + upper) / 2
        cm = np.cos(m)
        cn = (20 - 8 * cm - level) / (8 + 4 * cm)
        sn = np.sqrt(np.maximum(0, 1 - cn**2))
        # Compare transverse / normal group velocity with the geometric ray.
        turn_more = np.sin(m) * (8 + 4 * cn) < abs(slope) * sn * (8 + 4 * cm)
        lower = np.where(turn_more, m, lower)
        upper = np.where(turn_more, upper, m)
    return np.sign(slope) * (lower + upper) / 2


def coordinate_screen(time_step, balanced, amplitude):
    """Measure the unchanged update with either repaired preparation."""
    nx, ny = (228, 208) if balanced else (164, 152)
    x, y = np.indices((nx, ny), sparse=True)
    origin, wall, center = 34, 59, ny // 2
    left, right = np.abs(y - center + 12) <= 5, np.abs(y - center - 12) <= 5
    mask = (x == wall) & (y >= 0)
    material = np.stack((mask & ~(left | right), mask & ~left, mask & ~right, mask), axis=-1)
    current = np.zeros((4, nx, ny, 4), dtype=complex if balanced else float)

    wavelength = 9
    k = 2 * np.pi / wavelength
    omega = 2 * np.arcsin(time_step * np.sqrt(24 * (1 - np.cos(k))) / 2) / time_step
    speed = 12 * time_step * np.sin(k) / np.sin(omega * time_step)

    def incident(t):
        distance = x - origin - speed * t
        envelope = np.maximum(1 - (distance / 16) ** 2, 0) ** 4
        return amplitude * envelope * np.cos(k * distance)

    if balanced:
        occupied = 24
        radius = 19 * np.sqrt(1 - (occupied**2 / 1083) ** (1 / 5))
        current[0] = occupied * material
        current[2] = np.where(material, radius, 19)
        previous = current.copy()
        phase_real = 1 - time_step**2 * (occupied**2 + radius**2) / 2
        previous[0] *= phase_real - 1j * np.sqrt(1 - phase_real**2)
        previous[3] = incident(-time_step)[..., None]
        current[3] = incident(0)[..., None]
    else:
        origin = wall - 1
        current[0] = 22 * material
        current[2] = np.where(material, 15, 19)
        current[3] = amplitude * np.broadcast_to(x == origin, (nx, ny))[..., None]
        previous = current.copy()
        previous[0] -= time_step * 176 * material
        previous[3] -= time_step * 16 * current[3]
    assert not np.any(previous[3, wall:]) and not np.any(current[3, wall:])

    depths = np.array([45, 65, 80] if balanced else [30, 45, 60])
    transverse = np.arange(-46, 47) if balanced else np.arange(-33, 34)
    arrival = ((wall - origin) + np.hypot(depths[:, None], transverse[None, :])) / speed
    records = np.zeros((len(depths), len(transverse), 4), dtype=complex)
    maximum = 0.0
    for index in range(round((np.max(arrival) + 6) / time_step) + 1):
        t = index * time_step
        envelope = np.maximum(1 - ((t - arrival) / 6) ** 2, 0) ** 2
        receiver = current[3, wall + depths[:, None], center + transverse[None, :]]
        records += time_step * envelope[..., None] * np.exp(1j * omega * t) * receiver
        peak = float(np.max(np.abs(current)))
        if not np.isfinite(peak) or peak > 100:
            return {"step": time_step, "bounded": False, "time": t,
                    "field_peak": peak if np.isfinite(peak) else None}
        maximum = max(maximum, peak)
        previous, current = current, step(previous, current, time_step)

    two, one_left, one_right = np.moveaxis(records[..., :3] - records[..., 3:], 2, 0)
    single_power = np.abs(one_left)**2 + np.abs(one_right)**2
    intensity = np.abs(two)**2 / np.maximum(single_power, 1e-24)
    projected_sine = transverse[None, :] / np.hypot(depths[:, None], transverse[None, :])
    target = 1 + np.cos(k * 24 * projected_sine)
    lattice_phase = 24 * transverse_mode(k, transverse[None, :] / depths[:, None])
    lattice_target = 1 + np.cos(lattice_phase)
    measured = single_power > 0.1 * np.max(single_power, axis=1, keepdims=True)
    observations = []
    center_index = len(transverse) // 2
    for j, depth in enumerate(depths):
        dark_index = int(np.argmin(np.abs(projected_sine[j] - wavelength / 48)))
        observations.append({
            "depth": int(depth),
            "normalized_center": float(intensity[j, center_index]),
            "normalized_at_first_predicted_dark": float(intensity[j, dark_index]),
            "target_at_same_position": float(target[j, dark_index]),
            "rms_shape_error": float(np.sqrt(np.mean((intensity[j, measured[j]] - target[j, measured[j]])**2))),
            "lattice_rms_shape_error": float(np.sqrt(np.mean(
                (intensity[j, measured[j]] - lattice_target[j, measured[j]])**2
            ))),
            "relative_additivity_error": float(
                np.linalg.norm(two[j]-one_left[j]-one_right[j]) / np.linalg.norm(two[j])
            ),
            "relative_lattice_phase_error": float(
                np.linalg.norm(one_right[j]-np.exp(-1j*lattice_phase[j])*one_left[j])
                / np.linalg.norm(one_left[j])
            ),
        })
    return {"step": time_step, "amplitude": amplitude, "bounded": True,
            "field_peak": maximum, "screens": observations}



def leading_screen(delay):
    """Read the original launch in a forward window at a fixed layer delay."""
    depths = (20, 40, 70, 100)
    step_size = 1 / 16
    depth_origin, height, width = 12, 244, 440
    depth, baseline = np.indices((height, width), sparse=True)
    depth = depth - depth_origin
    baseline = baseline - width // 2
    material_plane = np.broadcast_to(depth == 1, (height, width))
    left = np.abs(baseline + 12) <= 5
    right = np.abs(baseline - 12) <= 5
    material = np.stack((
        material_plane & ~(left | right), material_plane & ~left,
        material_plane & ~right, material_plane,
    ), axis=-1)
    current = np.zeros((4, height, width, 4))
    current[0] = 22 * material
    current[2] = np.where(material, 15, 19)
    current[3] = (depth == 0)[..., None]
    previous = current.copy()
    previous[0] /= 2
    previous[3] = 0
    center = width // 2
    observations = []
    for layer in range(1, max(depths) + delay + 1):
        station = layer - delay
        if station in depths:
            fields = current[3, depth_origin + station, center - 45:center + 46]
            total, one_left, one_right = (fields[:, :3] - fields[:, 3:]).T
            peak = np.max(np.abs(total))
            if np.isfinite(peak) and peak > 0:
                total, one_left, one_right = np.array([total, one_left, one_right]) / peak
                center_amplitude = total[45]
                center_power = one_left[45] ** 2 + one_right[45] ** 2
                observations.append({
                    "depth": station,
                    "contrast_peak": float(peak),
                    "center_over_peak_amplitude": float(center_amplitude),
                    "center_over_single_opening_power": (
                        float(center_amplitude**2 / center_power) if center_power else None
                    ),
                    "relative_additivity_error": float(np.max(np.abs(total-one_left-one_right))),
                    "signed_profile": total[5:86:10].round(5).tolist(),
                })
            else:
                observations.append({"depth": station, "finite": bool(np.isfinite(peak))})
        with np.errstate(over="ignore", invalid="ignore"):
            new = step(previous, current, step_size)
            new[:, :max(0, layer + 1 - delay + depth_origin)] = 0
        previous, current = current, new
    return {"delay": delay, "screens": observations}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=("original", "timestep", "balanced", "leading"))
    parser.add_argument("--step", type=float)
    parser.add_argument("--duration", type=float, default=6)
    parser.add_argument("--amplitude", type=float)
    parser.add_argument("--delay", type=int, default=7)
    arguments = parser.parse_args()
    if arguments.case == "leading":
        if arguments.step is not None and arguments.step != 1 / 16:
            parser.error("The leading window uses the original V3.7 step of 1/16.")
        if not 1 <= arguments.delay <= 12:
            parser.error("The leading-window diagnostic accepts delays between 1 and 12.")
    elif arguments.step is None:
        parser.error("--step is required for this diagnostic.")
    if arguments.case == "original":
        result = original_controls(arguments.step, arguments.duration)
    elif arguments.case == "leading":
        result = leading_screen(arguments.delay)
    else:
        balanced = arguments.case == "balanced"
        amplitude = arguments.amplitude if arguments.amplitude is not None else (0.025 if balanced else 1)
        result = coordinate_screen(arguments.step, balanced, amplitude)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
