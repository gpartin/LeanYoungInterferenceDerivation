"""Pair the fixed raw receiver with the exact live-history exterior forces."""

import argparse
import json
import time

import numpy as np
from numba import config, njit, prange, set_num_threads

from layered_chi_compensation import well_increment
from layered_fixed_scale_probe import prepare
from layered_wall_adjoint_probe import compiled_step_into, difference_at, square_abs, verify


@njit(parallel=True)
def dual_step(old, now, future, cut, h2):
    height, width, channels = now.shape
    for i in prange(cut, height):
        up, down = (i-1) % height, (i+1) % height
        for j in range(width):
            left, right = (j-1) % width, (j+1) % width
            for k in range(channels):
                lap = difference_at(now, i, j, k, up, down, left, right)
                future[i,j,k] = 2*now[i,j,k]-old[i,j,k]-2*h2*lap


@njit(parallel=True)
def pair_depth_rows(dual, q, area, dark, cut, h2, rows):
    height, width, channels = dual.shape
    for i in prange(cut, height):
        up, down = (i-1) % height, (i+1) % height
        for k in range(channels):
            rows[i,0,k] = 0
            rows[i,1,k] = 0
        for j in range(width):
            left, right = (j-1) % width, (j+1) % width
            v = q[3,i,j,0]
            density = dark[i,j]
            delta = square_abs(q[2,i,j,0])-density+square_abs(v)
            illumination = -well_increment(density-361, delta)*v
            base = -(square_abs(q[0,i,j,0])+square_abs(q[1,i,j,0])
                     +(3/19**8)*(density-361)**5)*v
            base += (2/361)*q[0,i,j,0].conjugate()*difference_at(area,i,j,0,up,down,left,right)
            if up < cut:
                base += 8*q[3,up,j,0]+2*(q[3,up,left,0]+q[3,up,right,0])
            if down < cut:
                base += 8*q[3,down,j,0]+2*(q[3,down,left,0]+q[3,down,right,0])
            for k in range(channels):
                x = h2*dual[i,j,k]
                rows[i,0,k] += x*base
                rows[i,1,k] += x*illumination


def verify_receiver_pairing():
    """Exercise both endpoint indices with a nonzero final sample."""
    rng = np.random.default_rng(71)
    h2 = (1/128)**2
    cut = 2
    rows, columns = 6, 7
    nsteps = 9
    shape = (rows, columns, 1)
    load = rng.normal(size=(nsteps+1, *shape))+1j*rng.normal(size=(nsteps+1, *shape))
    forcing = rng.normal(size=(nsteps, *shape))+1j*rng.normal(size=(nsteps, *shape))
    load[:, :cut] = 0
    forcing[:, :cut] = 0
    old, now, future = (np.zeros(shape, dtype=np.complex128) for _ in range(3))
    directly = 0j
    for n in range(nsteps):
        directly += np.sum(load[n]*now)
        dual_step(old, now, future, cut, h2)
        future += h2*forcing[n]
        old, now, future = now, future, old
    directly += np.sum(load[-1]*now)
    over_sources = 0j
    for state in (old, now, future):
        state.fill(0)
    for n in range(nsteps, -1, -1):
        if n < nsteps:
            over_sources += h2*np.sum(now*forcing[n])
        dual_step(future, now, old, cut, h2)
        old += load[n]
        future, now, old = now, old, future
    np.testing.assert_allclose(over_sources, directly, atol=2e-16, rtol=2e-14)


def run(scale, threads, band_width):
    set_num_threads(min(threads, config.NUMBA_NUM_THREADS))
    verify()
    verify_receiver_pairing()
    h = 1/128
    old, now, speed, omega, setup = prepare(scale, h, False)
    print(json.dumps({"phase": "prepared", **setup}), flush=True)
    height, width = now.shape[1:3]
    nsteps = 7015*scale
    screen, cut = 170*scale, 71*scale
    offsets = np.array([0, 18, 19, 20])
    patch = np.arange(-(scale//2), scale//2+1)
    footprint = np.full(len(patch), 1./scale)
    if scale % 2 == 0:
        footprint[[0, -1]] *= .5
    samples = offsets[:, None]*scale+patch
    locations = width//2+samples
    arrivals = (39*scale+np.hypot(100*scale, samples))/speed
    time_grid = h*np.arange(nsteps+1)
    weights = np.maximum(1-((time_grid[:, None, None]-arrivals)/(7*scale))**2, 0.)**2
    weights = (h/scale)*weights*np.exp(1j*omega*time_grid[:, None, None])*footprint
    channels = np.arange(len(offsets))[:, None]
    future = np.zeros((height, width, len(offsets)), dtype=now.dtype)
    dual = np.zeros_like(future)
    previous = np.zeros_like(future)
    start = time.perf_counter()
    for n in range(nsteps, -1, -1):
        dual_step(future, dual, previous, cut, h*h)
        previous[screen, locations, channels] += weights[n]
        future, dual, previous = dual, previous, future
    print(json.dumps({"phase": "backward", "seconds": time.perf_counter()-start}), flush=True)

    # Replay just the linear receiver forward. The live nonlinear state starts
    # from the original initial layers and always evolves forward.
    spare = np.empty_like(now)
    area = np.empty_like(now[0])
    dark = abs(now[2, :, :, 0])**2
    rows = np.zeros((height, 2, len(offsets)), dtype=now.dtype)
    stride = band_width*scale
    starts = np.arange(cut, height, stride)
    time_depth = np.empty((nsteps, len(starts), 2, len(offsets)), dtype=now.dtype)
    raw = np.zeros(len(offsets), dtype=now.dtype)
    for n in range(nsteps):
        raw += np.sum(weights[n]*now[3,screen,locations,0], axis=1)
        compiled_step_into(old, now, h, spare, area)
        pair_depth_rows(future, now, area, dark, cut, h*h, rows)
        time_depth[n] = np.add.reduceat(rows, starts, axis=0)
        dual_step(dual, future, previous, cut, h*h)
        previous[screen, locations, channels] += weights[n]
        dual, future, previous = future, previous, dual
        old, now, spare = now, spare, old
        if (n+1) % (2000*scale) == 0:
            print(json.dumps({"phase": "forward", "updates": n+1,
                              "seconds": time.perf_counter()-start}), flush=True)
    raw += np.sum(weights[-1]*now[3,screen,locations,0], axis=1)
    base, illumination = np.sum(time_depth, axis=(0,1))
    reconstruction = np.max(abs(raw-base-illumination))
    terminal = np.max(abs(future))
    if not np.isfinite(reconstruction) or reconstruction > 3e-9 or terminal > 1e-8:
        raise ArithmeticError(f"Receiver reconstruction failed: {reconstruction}, terminal {terminal}")

    def pair(z):
        return [[v.real, v.imag] for v in z]

    unit = abs(raw[0])**2
    report = []
    temporal = time_depth[:,:,1,:].sum(axis=1)
    spatial_temporal = time_depth[:,:,1,:].reshape(-1, len(offsets))
    for b, k in ((0, .02), (1, 1.), (3, 1.)):
        reserve = k*abs(base[b])**2-abs(base[2])**2
        row = {"bright": int(offsets[b]), "reserve_over_center": reserve/unit,
               "raw_margin_over_center": (k*abs(raw[b])**2-abs(raw[2])**2)/unit}
        for label, blocks in (("per_time", temporal), ("per_time_depth_band", spatial_temporal)):
            linear = 2*(k*(base[b].conjugate()*blocks[:,b]).real
                        -(base[2].conjugate()*blocks[:,2]).real)
            cost = np.maximum(-linear, 0).sum()
            cost += abs(blocks[:,2].real).sum()**2+abs(blocks[:,2].imag).sum()**2
            row[label] = {"reserve_fraction": cost/reserve, "remaining_over_center": (reserve-cost)/unit}
        report.append(row)
    print(json.dumps({"phase": "paired", "scale": scale, "band_width": band_width,
                      "raw": pair(raw), "base": pair(base),
                      "illumination": pair(illumination), "margins": report,
                      "reconstruction_error": reconstruction, "terminal_error": terminal,
                      "seconds": time.perf_counter()-start}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scale", type=int, required=True)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--band-width", type=int, default=16,
                        help="Depth band width in cells on the original grid.")
    args = parser.parse_args()
    if min(args.scale, args.threads, args.band_width) < 1:
        parser.error("Use positive scales, thread counts and band widths.")
    run(args.scale, args.threads, args.band_width)
