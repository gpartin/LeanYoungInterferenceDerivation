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


def run(scale, threads):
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
    start = time.perf_counter()
    for n in range(7015*scale+1):
        t = n*step
        window = np.maximum(1-((t-arrivals)/(7*scale))**2, 0.)**2
        weight = (step/scale)*np.exp(1j*omega*t)*window
        records[0] += weight*now[3, screen, y, 0]
        records[1:] += weight*channel_now[:, screen, y, 0]
        if np.any(window):
            transverse = abs(now[3, screen, y, 0])**2
            axial_defect = abs(now[2, screen, y, 0])**2-dark_density[screen, y]
            local_weight = window*footprint
            moments[0] += np.sum(local_weight*transverse**2, axis=1)
            moments[1] += np.sum(local_weight*axial_defect*transverse, axis=1)
            moments[2] += np.sum(local_weight*(axial_defect+transverse)**2, axis=1)
        if n == 7015*scale:
            break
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

    def pairs(values):
        return [[z.real, z.imag] for z in values]

    print(json.dumps({
        "phase": "compensation", "scale": scale, "offsets": offsets.tolist(),
        "raw": pairs(raw), "dark": pairs(dark), "transverse_only": pairs(transverse),
        "axial_response": pairs(axial), "live_restoring": pairs(total),
        "restoring_split_error": float(error),
        "local_axial_anticorrelation": (-moments[1]/moments[0]).tolist(),
        "local_uncompensated_density_rms": np.sqrt(moments[2]/moments[0]).tolist(),
        "seconds": time.perf_counter()-start,
    }), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scale", type=int, required=True)
    parser.add_argument("--threads", type=int, default=4)
    args = parser.parse_args()
    if args.scale < 1 or args.threads < 1:
        parser.error("Use positive scales and thread counts.")
    run(args.scale, args.threads)
