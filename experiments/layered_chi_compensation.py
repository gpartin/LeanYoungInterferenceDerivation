"""Trace the live axial correction through the original Young receiver."""

import argparse
import json
import time

import numpy as np
from numba import config, njit, prange, set_num_threads

from layered_fixed_scale_probe import prepare
from layered_wall_adjoint_probe import compiled_step_into, difference_at, square_abs, verify


@njit(inline="always")
def well_increment(defect, increment):
    middle = defect+increment/2
    return (3/19**8)*increment*(5*middle**4+2.5*increment**2*middle**2+increment**4/16)


@njit(parallel=True)
def accumulate_illumination(primitive, live, dark_density, cut):
    """Update the signed time primitive and return its unnormalized spatial norm squared."""
    height, width = dark_density.shape
    result = 0.
    for i in prange(cut, height):
        for j in range(width):
            v = live[3, i, j, 0]
            dark = dark_density[i, j]
            delta = square_abs(live[2, i, j, 0])-dark+square_abs(v)
            primitive[i, j] -= well_increment(dark-361, delta)*v
            result += square_abs(primitive[i, j])
    return result


@njit(parallel=True)
def advance_restoring_channels(old, now, future, live, dark_density, cut, step):
    height, width = dark_density.shape
    for i in prange(cut, height):
        up, down = i-1, (i+1) % height
        for j in range(width):
            left, right = (j-1) % width, (j+1) % width
            v = live[3, i, j, 0]
            axial = square_abs(live[2, i, j, 0])
            transverse = square_abs(v)
            dark = dark_density[i, j]
            drives = (
                -(3/19**8)*(dark-361)**5*v,
                -well_increment(dark-361, transverse)*v,
                -well_increment(dark-361+transverse, axial-dark)*v,
                -(3/19**8)*(axial+transverse-361)**5*v,
            )
            for k, drive in enumerate(drives):
                spring = difference_at(now[k], i, j, 0, up, down, left, right)
                future[k, i, j, 0] = 2*now[k, i, j, 0]-old[k, i, j, 0]+step**2*(drive-2*spring)


def signed_fringe_budget(raw, illuminated, offsets, tested_steps=None):
    """Compare the signed correction with the additive same-history reserve."""
    base = raw-illuminated
    center, left, dark, right = (offsets.index(y) for y in (0, 18, 19, 20))
    unit = abs(raw[center])**2
    dark_cost = abs(illuminated[dark])**2
    rows = []
    for b, k in ((center, .02), (left, 1.), (right, 1.)):
        reserve = k*abs(base[b])**2-abs(base[dark])**2
        signed = 2*(k*(base[b].conjugate()*illuminated[b]).real
                    -(base[dark].conjugate()*illuminated[dark]).real)
        row = {
            "bright_offset": offsets[b], "reserve_over_center_power": reserve/unit,
            "signed_change_over_center_power": signed/unit,
            "dark_quadratic_cost_over_center_power": dark_cost/unit,
            "raw_margin_over_center_power": (k*abs(raw[b])**2-abs(raw[dark])**2)/unit,
        }
        if tested_steps is not None:
            linear_steps = 2*(k*(base[b].conjugate()*tested_steps[:, b]).real
                             -(base[dark].conjugate()*tested_steps[:, dark]).real)
            dark_steps = tested_steps[:, dark]
            adverse = np.sum(np.maximum(-linear_steps, 0))
            cost = np.sum(abs(dark_steps.real))**2+np.sum(abs(dark_steps.imag))**2
            row["adverse_time_cost_over_center_power"] = adverse/unit
            row["dark_quadrature_cost_over_center_power"] = cost/unit
            row["remaining_time_budget_over_center_power"] = (reserve-adverse-cost)/unit
        rows.append(row)
    return rows


def run(scale, threads, primitive_budget=False):
    set_num_threads(min(threads, config.NUMBA_NUM_THREADS))
    verify()
    step = 1/128
    old, now, speed, omega, setup = prepare(scale, step, False)
    print(json.dumps({"phase": "prepared", **setup}), flush=True)
    spare = np.empty_like(now)
    area = np.empty_like(now[0])
    dark_density = abs(now[2, :, :, 0])**2
    channel_old = np.zeros_like(now)
    channel_now = np.zeros_like(now)
    channel_spare = np.zeros_like(now)

    offsets = np.array([0, 18, 19, 20, 32])
    patch = np.arange(-(scale//2), scale//2+1)
    footprint = np.ones(len(patch))/scale
    if scale % 2 == 0:
        footprint[[0, -1]] *= .5
    sample_offsets = offsets[:, None]*scale+patch
    y = now.shape[2]//2+sample_offsets
    screen, cut = 170*scale, 71*scale
    arrivals = (39*scale+np.hypot(100*scale, sample_offsets))/speed
    records = np.zeros((5, *y.shape), dtype=now.dtype)
    moments = np.zeros((3, len(offsets)))
    if primitive_budget:
        primitive = np.zeros_like(dark_density, dtype=now.dtype)
        primitive_norm_sum = 0.
        active_end = np.minimum(7015*scale, np.ceil((arrivals+7*scale).max(axis=1)/step)).astype(int)
        active_primitive_sum = np.zeros(len(offsets))
        response_prefix = np.zeros(y.shape, dtype=now.dtype)
        tested_steps = np.zeros((7015*scale+1, len(offsets)), dtype=now.dtype)
    else:
        tested_steps = None
    start = time.perf_counter()
    for n in range(7015*scale+1):
        t = n*step
        window = np.maximum(1-((t-arrivals)/(7*scale))**2, 0.)**2
        weight = (step/scale)*np.exp(1j*omega*t)*window
        records[0] += weight*now[3, screen, y, 0]
        records[1:] += weight*channel_now[:, screen, y, 0]
        if primitive_budget:
            response_prefix += channel_now[1, screen, y, 0]+channel_now[2, screen, y, 0]
            next_weight = 0
            if n < 7015*scale:
                next_t = (n+1)*step
                next_window = np.maximum(1-((next_t-arrivals)/(7*scale))**2, 0.)**2
                next_weight = (step/scale)*np.exp(1j*omega*next_t)*next_window
            tested_steps[n] = ((weight-next_weight)*response_prefix) @ footprint
        if np.any(window):
            transverse = abs(now[3, screen, y, 0])**2
            axial_defect = abs(now[2, screen, y, 0])**2-dark_density[screen, y]
            local_weight = window*footprint
            moments[0] += np.sum(local_weight*transverse**2, axis=1)
            moments[1] += np.sum(local_weight*axial_defect*transverse, axis=1)
            moments[2] += np.sum(local_weight*(axial_defect+transverse)**2, axis=1)
        if n == 7015*scale:
            break
        if primitive_budget:
            norm = np.sqrt(accumulate_illumination(primitive, now, dark_density, cut))
            primitive_norm_sum += norm
            active_primitive_sum[active_end >= n+1] += norm
        compiled_step_into(old, now, step, spare, area)
        advance_restoring_channels(channel_old, channel_now, channel_spare,
                                   now, dark_density, cut, step)
        old, now, spare = now, spare, old
        channel_old, channel_now, channel_spare = channel_now, channel_spare, channel_old
        if (n+1) % (2000*scale) == 0:
            print(json.dumps({"phase": "evolving", "scale": scale, "updates": n+1,
                              "seconds": time.perf_counter()-start}), flush=True)

    raw, dark, transverse, axial, total = records @ footprint
    error = np.max(abs(dark+transverse+axial-total))
    if not np.isfinite(error) or error > 1e-9:
        raise ArithmeticError(f"The three split drives did not reconstruct the live restoring tone: {error}.")
    if not np.all(moments[0] > 0):
        raise ArithmeticError("The detector density test needs a nonzero transverse moment.")
    if tested_steps is not None:
        tested_error = np.max(abs(np.sum(tested_steps, axis=0)-transverse-axial))
        if not np.isfinite(tested_error) or tested_error > 1e-9:
            raise ArithmeticError(f"The signed time test did not reproduce the illuminated tone: {tested_error}.")

    def pairs(values):
        return [[z.real, z.imag] for z in values]

    result = {
        "phase": "compensation", "scale": scale, "offsets": offsets.tolist(),
        "raw": pairs(raw), "dark": pairs(dark), "transverse_only": pairs(transverse),
        "axial_response": pairs(axial), "live_restoring": pairs(total),
        "restoring_split_error": float(error),
        "signed_fringe_budget": signed_fringe_budget(raw, transverse+axial, offsets.tolist(), tested_steps),
        "local_axial_anticorrelation": (-moments[1]/moments[0]).tolist(),
        "local_uncompensated_density_rms": np.sqrt(moments[2]/moments[0]).tolist(),
        "seconds": time.perf_counter()-start,
    }
    if primitive_budget:
        gain = (40*step**2/scale)*(7015/10+1)
        result["primitive_norm_sum"] = primitive_norm_sum
        result["primitive_gain_bound"] = gain
        result["primitive_tone_bound"] = gain*primitive_norm_sum
        result["active_end_upper"] = active_end.tolist()
        result["active_primitive_norm_sums"] = active_primitive_sum.tolist()
        result["active_primitive_tone_bounds"] = (gain*active_primitive_sum).tolist()
        result["primitive_tested_tone_error"] = float(tested_error)
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scale", type=int, required=True)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--primitive-budget", action="store_true",
                        help="Measure accumulated spatial norms of signed force prefixes.")
    args = parser.parse_args()
    if args.scale < 1 or args.threads < 1:
        parser.error("Use positive scales and thread counts.")
    run(args.scale, args.threads, args.primitive_budget)
