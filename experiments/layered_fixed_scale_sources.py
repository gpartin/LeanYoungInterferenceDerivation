"""Resolve the four causal screen contributions from the same live V3.7 shot."""

import argparse
import json
import time

import numpy as np
from numba import config, njit, prange, set_num_threads

from layered_fixed_scale_probe import prepare
from layered_wall_adjoint_probe import compiled_step_into, difference_at, square_abs, verify


@njit(parallel=True)
def advance_channels(old, now, target, live, area, cut, step):
    nx, ny = area.shape[:2]
    for j in prange(ny):
        left = (j-1) % ny
        right = (j+1) % ny
        for i in range(cut, nx):
            up, down = i-1, (i+1) % nx
            signal = live[3, i, j, 0]
            p = live[0, i, j, 0]
            matter = -(square_abs(p)+square_abs(live[1, i, j, 0]))*signal
            defect = square_abs(live[2, i, j, 0])+square_abs(signal)-361
            well = -3*defect**5*signal/19**8
            reciprocal = 2*p.conjugate()*difference_at(area, i, j, 0, up, down, left, right)/361
            interface = 0j
            if i == cut or i == nx-1:
                neighbor = up if i == cut else down
                interface = 2*(4*live[3, neighbor, j, 0] +
                               live[3, neighbor, left, 0]+live[3, neighbor, right, 0])
            for k, drive in enumerate((interface, matter, well, reciprocal)):
                spring = difference_at(now[k], i, j, 0, up, down, left, right)
                target[k, i, j, 0] = 2*now[k, i, j, 0]-old[k, i, j, 0]+step**2*(drive-2*spring)


def run(scale, cut, threads):
    set_num_threads(min(threads, config.NUMBA_NUM_THREADS))
    verify()
    step = 1/128
    old, now, speed, omega, receipt = prepare(scale, step, False)
    print(json.dumps({"phase": "prepared", "cut": cut, **receipt}), flush=True)
    spare = np.empty_like(now)
    area = np.empty_like(now[0])
    channel_old = np.zeros_like(now)
    channel_now = np.zeros_like(now)
    channel_spare = np.zeros_like(now)
    offsets = np.array([0, 18, 19, 20, 32])
    patch = np.arange(-(scale//2), scale//2+1)
    weights = np.ones(len(patch))/scale
    if scale % 2 == 0:
        weights[[0, -1]] *= .5
    sample_offsets = offsets[:, None]*scale+patch
    y = now.shape[2]//2+sample_offsets
    arrivals = (39*scale+np.hypot(100*scale, sample_offsets))/speed
    records = np.zeros((5, *y.shape), dtype=np.complex128)
    start = time.perf_counter()
    for n in range(7015*scale+1):
        time_at_step = n*step
        window = np.maximum(1-((time_at_step-arrivals)/(7*scale))**2, 0.)**2
        weight = (step/scale)*np.exp(1j*omega*time_at_step)*window
        records[0] += weight*now[3, 170*scale, y, 0]
        records[1:] += weight*channel_now[:, 170*scale, y, 0]
        if n == 7015*scale:
            break
        compiled_step_into(old, now, step, spare, area)
        advance_channels(channel_old, channel_now, channel_spare, now, area, cut*scale, step)
        old, now, spare = now, spare, old
        channel_old, channel_now, channel_spare = channel_now, channel_spare, channel_old
        if n % (2000*scale) == 0:
            print(json.dumps({"phase": "evolving", "scale": scale, "updates": n,
                              "seconds": time.perf_counter()-start}), flush=True)
    raw, *channels = records @ weights
    residual = np.max(abs(raw-np.sum(channels, axis=0)))
    if not np.isfinite(residual) or residual > 1e-9:
        raise ArithmeticError(f"The same-history source sum did not reconstruct the screen: {residual}.")
    print(json.dumps({
        "phase": "screen", "scale": scale, "cut": cut, "offsets": offsets.tolist(),
        "seconds": time.perf_counter()-start, "max_complex_residual": float(residual),
        "raw": [[z.real, z.imag] for z in raw],
        "sources": {name: [[z.real, z.imag] for z in channel]
                    for name, channel in zip(("interface", "matter", "restoring", "area"), channels)},
    }), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scale", type=int, required=True)
    parser.add_argument("--cut", type=int, choices=(71, 75), default=71)
    parser.add_argument("--threads", type=int, default=4)
    args = parser.parse_args()
    if args.scale < 1 or args.threads < 1:
        parser.error("Use positive scales and thread counts.")
    run(args.scale, args.cut, args.threads)
