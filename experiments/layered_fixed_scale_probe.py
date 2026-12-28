"""Fixed-geometry coordinate refinement of the live, raw Young screen."""

import argparse
import json
import time

import numpy as np
from numba import config, njit, prange, set_num_threads
from scipy.sparse import coo_matrix
from scipy.fft import next_fast_len

from layered_wall_adjoint_probe import compiled_step, compiled_step_into, difference_at, square_abs, verify
from live_slit_wall_comparison import balance_chi, projected_difference, well


@njit(parallel=True)
def transverse_receipt(now, cut):
    squared = 0.0
    peak = 0.0
    peak_exterior = 0.0
    for x in prange(now.shape[1]):
        for y in range(now.shape[2]):
            v = now[3, x, y, 0]
            density = v.real*v.real+v.imag*v.imag
            peak = max(peak, density)
            if x >= cut:
                squared += density
                peak_exterior = max(peak_exterior, density)
    return peak, peak_exterior, squared


def position_energy_per_site(q):
    p, b, c, v = q[..., 0]
    matter = abs(p)**2+abs(b)**2
    clock = abs(c)**2+abs(v)**2
    w = c*b-v*p
    energy = np.mean((clock-361)**6/(4*19**8)+clock*matter/2+matter**2/4)
    for dx, dy, weight in ((1, 0, 4), (0, 1, 4), (1, 1, 1), (1, -1, 1)):
        shift = (dx, dy)
        energy += weight*np.mean(abs(c-np.roll(c, shift, axis=(0, 1)))**2 +
                                 abs(v-np.roll(v, shift, axis=(0, 1)))**2 +
                                 abs(w-np.roll(w, shift, axis=(0, 1)))**2/361)
    return energy


def centered_energy_per_site(old, now, step):
    kinetic = np.mean(np.sum(abs(now-old)**2, axis=0))/(2*step**2)
    return kinetic+(position_energy_per_site(old)+position_energy_per_site(now))/2


def peak_sample(now, dark_radius, scale, n, cut=0):
    signal = now[3, cut:, :, 0]
    i, j = np.unravel_index(np.argmax(abs(signal)), signal.shape)
    i += cut
    local = now[:, i, j, 0]
    transverse = abs(local[3])
    matter = abs(local[0])**2+abs(local[1])**2
    clock = abs(local[2])**2+transverse**2
    return {
        "updates": n, "depth": i/scale, "offset": (j-now.shape[2]//2)/scale,
        "transverse_chi": transverse, "axial_chi": abs(local[2]), "axial_psi": abs(local[0]),
        "transverse_psi": abs(local[1]), "dark_radius": dark_radius[i, j],
        "matter_load_abs": matter*transverse, "restoring_load_abs": abs(well(clock))*transverse,
    }


@njit(parallel=True)
def frozen_axial_step(old, now, matter, radius_squared, step, future, product):
    """Keep axial fields fixed and evaluate the full nonlinear transverse force."""
    height, width, _ = now.shape
    for i in prange(height):
        for j in range(width):
            product[i, j, 0] = matter[i, j]*now[i, j, 0]
    for i in prange(height):
        up, down = (i-1) % height, (i+1) % height
        for j in range(width):
            left, right = (j-1) % width, (j+1) % width
            v = now[i, j, 0]
            p = matter[i, j]
            density = radius_squared[i, j]+square_abs(v)
            onsite = (p*p+3*(density-361)**5/19**8)*v
            spring = 2*difference_at(now, i, j, 0, up, down, left, right)
            area = (2*p/361)*difference_at(product, i, j, 0, up, down, left, right)
            future[i, j, 0] = 2*v-old[i, j, 0]-step*step*(onsite+spring+area)


def verify_frozen_axial():
    rng = np.random.default_rng(71)
    old = rng.normal(size=(4, 8, 9, 1)).astype(np.complex128)
    now = old.copy()
    now[1] = 0
    now[3] += 1j*rng.normal(size=now[3].shape)
    step = 1/128
    native = compiled_step(old, now, step)
    scalar = np.empty_like(now[3])
    product = np.empty_like(scalar)
    frozen_axial_step(old[3], now[3], now[0, :, :, 0].real.copy(), abs(now[2, :, :, 0])**2,
                     step, scalar, product)
    np.testing.assert_allclose(scalar, native[3], rtol=2e-14, atol=2e-14)


def balance_reflected_wall(matter, scale):
    """Use exact depth and transverse reflections only during preparation."""
    nx, ny = matter.shape

    def orbits(count, twice_center):
        sites = np.arange(count)
        return np.unique(np.minimum(sites, (twice_center-sites) % count), return_inverse=True)

    rx, ix = orbits(nx, 130*scale-(scale % 2 == 0))
    ry, iy = orbits(ny, ny)
    label = ix[:, None]*len(ry)+iy
    orbit_matter = matter[np.ix_(rx, ry)]
    if not np.array_equal(orbit_matter.ravel()[label], matter):
        raise ArithmeticError("The exact reflected material classes disagree.")
    rows = []
    columns = []
    entries = []
    for dx in (-1, 0, 1):
        for dy in (-1, 0, 1):
            w = 20 if dx == dy == 0 else -4 if dx*dy == 0 else -1
            rows.append(np.arange(orbit_matter.size))
            columns.append(label[np.ix_((rx+dx) % nx, (ry+dy) % ny)].ravel())
            entries.append(np.full(orbit_matter.size, w))
    operator = coo_matrix((np.concatenate(entries), (np.concatenate(rows), np.concatenate(columns))),
                          shape=(orbit_matter.size, orbit_matter.size)).tocsr()
    radius, iterations, _ = balance_chi(orbit_matter, lap=operator)
    expanded = radius.ravel()[label]
    residual = 2*projected_difference(expanded)+(matter**2+well(expanded**2))*expanded
    peak = float(np.max(abs(residual)))
    if peak > 2e-9:
        raise ArithmeticError("The expanded wall failed the full periodic balance check.")
    return expanded, iterations, peak


def prepare(scale, step, density_preserving):
    nx, ny = 390*scale, 224*scale
    x, y = np.indices((nx, ny), sparse=True)
    y = y - ny//2
    layer = np.zeros((nx, 1), dtype=bool)
    for center in (60, 65, 70):
        distance = 2*(x-center*scale)
        layer |= (-scale <= distance) & (distance < scale)
    hole = (2*abs(y-12*scale) < 11*scale) | (2*abs(y+12*scale) < 11*scale)
    matter = 22*(layer & ~hole)
    radius, iterations, residual = balance_reflected_wall(matter, scale)
    k = 2*np.pi/(9*scale)
    omega = 2*np.arcsin(step*np.sqrt(24*(1-np.cos(k)))/2)/step
    speed = 12*step*np.sin(k)/np.sin(omega*step)
    cos_phase = 1-step**2*(matter**2+radius**2)/2
    initial = np.zeros((4, nx, ny, 1), dtype=np.complex128)
    initial[0, :, :, 0] = matter
    initial[2, :, :, 0] = radius
    previous = initial.copy()
    previous[0, :, :, 0] *= cos_phase-1j*np.sqrt(1-cos_phase*cos_phase)
    for target, t in ((previous, -step), (initial, 0.)):
        displacement = x-31*scale-speed*t
        envelope = np.maximum(1-(displacement/(19*scale))**2, 0.)**4
        target[3, :, :, 0] = np.where(x < 60*scale, 0.05*envelope*np.cos(k*displacement), 0.)
        if density_preserving:
            signal = target[3, :, :, 0].real
            # Keep the original wall and its dark axial profile on all
            # sites where the one incoming packet has no support.
            target[2, :, :, 0] = np.where(signal != 0, np.sqrt(radius**2-signal**2), radius)
    receipt = {"scale": scale, "shape": [nx, ny], "wall_solver_iterations": iterations,
               "wall_residual": residual, "carrier_cycles_across_baseline": 24/9,
               "carrier_cycles_to_screen": 100/9, "wave_number": k, "clock_rate": omega,
               "density_preserving_launch": density_preserving}
    return previous, initial, speed, omega, receipt


def propagate_exit_tone(tone, depth, destination, omega, step):
    """Free outgoing C19 angular-spectrum diagnostic at one frequency."""
    ky = 2*np.pi*np.fft.fftfreq(len(tone))
    c = np.cos(ky)
    spring_symbol = 2*(np.sin(omega*step/2)/step)**2
    cos_kx = (20-8*c-spring_symbol)/(8+4*c)
    kx = np.arccos(np.clip(cos_kx, -1, 1)).astype(np.complex128)
    evanescent = np.abs(cos_kx) > 1
    kx[evanescent] += 1j*np.arccosh(np.abs(cos_kx[evanescent]))
    return np.fft.ifft(np.fft.fft(tone)*np.exp(1j*kx*(destination-depth)))


def propagate_exit_history(readings, distance, step):
    """Band-resolved outgoing diagnostic with a zero-padded time interval."""
    n, width = readings.shape
    size = next_fast_len(2*n)
    spectrum = np.fft.fft2(readings, s=(size, width), axes=(0, 1))
    cosine_y = np.cos(2*np.pi*np.fft.fftfreq(width))
    frequencies = 2*np.pi*np.fft.fftfreq(size, step)
    for index, omega in enumerate(frequencies):
        spring_symbol = 2*(np.sin(omega*step/2)/step)**2
        cosine_x = (20-8*cosine_y-spring_symbol)/(8+4*cosine_y)
        real_kx = np.arccos(np.clip(cosine_x, -1, 1))
        imaginary_kx = np.arccosh(np.maximum(1, np.abs(cosine_x)))
        spectrum[index] *= np.exp((-1j*np.sign(omega)*real_kx-imaginary_kx)*distance)
    return np.fft.ifft2(spectrum, axes=(0, 1))[:n]


def run(scale, threads, density_preserving=False, step=1/128, exit_probe=False,
        transfer_probe=False, broadband_probe=False, amplitude_audit=False, wall="live",
        record_carrier=False):
    set_num_threads(min(threads, config.NUMBA_NUM_THREADS))
    verify()
    old, now, velocity, omega, receipt = prepare(scale, step, density_preserving)
    print(json.dumps({"phase": "prepared", "wall": wall, **receipt}), flush=True)
    spare = np.empty_like(now)
    area = np.empty_like(now[0])
    if wall == "frozen-axial":
        verify_frozen_axial()
        matter = now[0, :, :, 0].real.copy()
        radius_squared = abs(now[2, :, :, 0])**2
        old[:3] = spare[:3] = now[:3]
    elif wall == "frozen-solid":
        rows, columns = np.nonzero(now[0, :, :, 0])
        matter = now[0, rows, columns, 0].copy()
        radius = now[2, rows, columns, 0].copy()
        phase_increment = np.conj(old[0, rows, columns, 0]/matter)
    offsets = np.arange(-52, 53)
    # A centered one-unit detector in the carrier chart. A cell on
    # either edge contributes half its weight at even resolutions.
    patch = np.arange(-(scale//2), scale//2+1)
    spatial_weights = np.ones(len(patch))
    if scale % 2 == 0:
        spatial_weights[[0, -1]] = 0.5
    sample_offsets = offsets[:, None]*scale + patch
    y = now.shape[2]//2 + sample_offsets
    arrivals = (39*scale+np.hypot(100*scale, sample_offsets))/velocity
    tone = np.zeros(y.shape, dtype=np.complex128)
    record_exit = exit_probe or transfer_probe
    if record_exit:
        depths = np.array([71, 75])*scale
        exit_arrivals = (depths-31*scale)/velocity
        exit_tone = np.zeros((len(depths), now.shape[2]), dtype=np.complex128)
    if exit_probe:
        stop_updates = int(np.ceil((exit_arrivals[-1]+7*scale)/step))
    else:
        stop_updates = 7015*scale
    if broadband_probe:
        exit_history = np.empty((stop_updates+1, now.shape[2]), dtype=np.complex128)
    max_signal = 0.0
    max_exterior = 0.0
    exterior_power_sum = 0.0
    energy_samples = []
    onsets = []
    thresholds = iter((0.1, 1.0, 5.0, 10.0))
    threshold = next(thresholds, None)
    signal_peak = None
    exterior_peak = None
    if amplitude_audit:
        dark_radius = abs(now[2, :, :, 0])
    start = time.perf_counter()
    for n in range(stop_updates+1):
        if amplitude_audit:
            cut = 71*scale
            peak, peak_exterior, exterior_power = transverse_receipt(now, cut)
            if peak > max_signal:
                signal_peak = peak_sample(now, dark_radius, scale, n)
                max_signal = peak
            if peak_exterior > max_exterior:
                exterior_peak = peak_sample(now, dark_radius, scale, n, cut=cut)
                max_exterior = peak_exterior
            while threshold is not None and peak >= threshold**2:
                onsets.append({"threshold": threshold, **signal_peak})
                threshold = next(thresholds, None)
            exterior_power_sum += exterior_power
            if n % (1000*scale) == 0 or n == stop_updates:
                energy_samples.append([n, centered_energy_per_site(old, now, step)])
        t = step*n
        phase = (step/scale)*np.exp(1j*omega*t)
        if record_exit:
            window = np.maximum(1-((t-exit_arrivals)/(7*scale))**2, 0.)**2
            exit_tone += phase * window[:, None] * now[3, depths, :, 0]
        if broadband_probe:
            exit_history[n] = now[3, 71*scale, :, 0]
        if not exit_probe:
            window = np.maximum(1-((t-arrivals)/(7*scale))**2, 0.)**2
            tone += phase*window*now[3, 170*scale, y, 0]
        if n == stop_updates:
            break
        if wall == "frozen-axial":
            frozen_axial_step(old[3], now[3], matter, radius_squared, step, spare[3], area)
        else:
            compiled_step_into(old, now, step, spare, area)
            if wall == "frozen-solid":
                matter = matter*phase_increment
                spare[0, rows, columns, 0] = matter
                spare[1, rows, columns, 0] = 0
                spare[2, rows, columns, 0] = radius
        old, now, spare = now, spare, old
        if n % (2000*scale) == 0:
            checked = now[3] if wall == "frozen-axial" else now
            if not np.isfinite(checked).all():
                raise ArithmeticError("The illuminated native trajectory left the finite field range.")
            print(json.dumps({"phase": "evolving", "scale": scale, "updates": n,
                              "seconds": time.perf_counter()-start}), flush=True)
    if amplitude_audit:
        cells = (now.shape[1]-71*scale)*now.shape[2]
        print(json.dumps({
            "phase": "amplitude-audit", "scale": scale, "updates": stop_updates,
            "peak_transverse_amplitude": np.sqrt(max_signal),
            "peak_exterior_amplitude": np.sqrt(max_exterior),
            "global_peak_sample": signal_peak, "exterior_peak_sample": exterior_peak,
            "threshold_crossings": onsets,
            "exterior_spacetime_rms": np.sqrt(exterior_power_sum/(cells*(stop_updates+1))),
            "centered_energy_per_site_samples": energy_samples,
            "seconds": time.perf_counter()-start,
        }), flush=True)
    if exit_probe:
        lateral = np.arange(now.shape[2])-now.shape[2]//2
        left = 2*abs(lateral+12*scale) < 11*scale
        right = 2*abs(lateral-12*scale) < 11*scale
        outside = ~(left | right)
        dark_weight = np.exp(1j*np.pi*lateral/(24*scale))
        for depth, recorded in zip(depths, exit_tone):
            out = np.linalg.norm(recorded[outside])/np.linalg.norm(recorded)
            mismatch = np.linalg.norm(recorded[left]-recorded[right])/np.linalg.norm(recorded[left])
            center = abs(np.sum(recorded))
            dark_out = abs(np.dot(dark_weight[outside], recorded[outside]))/center
            dark_mismatch = abs(np.dot(dark_weight[right], recorded[right]-recorded[left]))/center
            print(json.dumps({"phase": "exit", "scale": scale, "depth": int(depth//scale),
                              "outside_aperture_tone_norm_fraction": float(out),
                              "translated_patch_mismatch": float(mismatch),
                              "dark_direction_outside_over_center_amplitude": float(dark_out),
                              "dark_direction_mismatch_over_center_amplitude": float(dark_mismatch)}), flush=True)
        return
    coarse_tone = (tone @ spatial_weights)/scale
    power = abs(coarse_tone)**2
    center = len(offsets)//2
    normalized = power/power[center]
    dark = np.argmin(normalized[center+12:center+27])+12
    phase_difference = (2*np.pi/9)*(np.hypot(100, offsets+12)-np.hypot(100, offsets-12))
    envelope = np.sinc((11/9)*offsets/np.hypot(100, offsets))**2
    comparison = np.cos(phase_difference/2)**2 * envelope
    region = abs(offsets) <= 40
    profile_rms = np.sqrt(np.mean((normalized[region]-comparison[region])**2))
    screen = {
        "phase": "screen", "wall": wall, "scale": scale, "updates": 7015*scale,
        "seconds": time.perf_counter()-start, "first_dark_offset": int(dark),
        "dark_to_center_power": float(normalized[center+dark]),
        "power_at_offset_19": float(normalized[center+19]),
        "center_tone": float(abs(coarse_tone[center])),
        "coordinate_young_profile_rms": float(profile_rms),
        "offsets": offsets.tolist(), "normalized_raw_power": normalized.tolist(),
    }
    if record_carrier:
        screen["carrier_real"] = coarse_tone.real.tolist()
        screen["carrier_imag"] = coarse_tone.imag.tolist()
    print(json.dumps(screen), flush=True)
    if transfer_probe:
        for d, recorded in zip(depths, exit_tone):
            predicted = propagate_exit_tone(recorded, d, 170*scale, omega, step)
            predicted_coarse = (predicted[y] @ spatial_weights)/scale
            profile = abs(predicted_coarse/predicted_coarse[center])**2
            rms = np.sqrt(np.mean((profile[region]-normalized[region])**2))
            print(json.dumps({"phase": "transfer", "scale": scale, "exit_depth": int(d//scale),
                              "rms_power_error": float(rms),
                              "predicted_power_at_19": float(profile[center+19]),
                              "measured_power_at_19": float(normalized[center+19])}), flush=True)
    if broadband_probe:
        predicted_history = propagate_exit_history(exit_history, 99*scale, step)
        prediction = np.zeros(y.shape, dtype=np.complex128)
        for n, layer in enumerate(predicted_history):
            t = n*step
            window = np.maximum(1-((t-arrivals)/(7*scale))**2, 0.)**2
            prediction += (step/scale)*window*np.exp(1j*omega*t)*layer[y]
        predicted_coarse = (prediction @ spatial_weights)/scale
        profile = abs(predicted_coarse/predicted_coarse[center])**2
        rms = np.sqrt(np.mean((profile[region]-normalized[region])**2))
        print(json.dumps({"phase": "broadband-transfer", "scale": scale, "exit_depth": 71,
                          "rms_power_error": float(rms),
                          "predicted_power_at_19": float(profile[center+19]),
                          "measured_power_at_19": float(normalized[center+19])}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scale", type=int, required=True)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--density-preserving-launch", action="store_true")
    parser.add_argument("--amplitude-audit", action="store_true",
                        help="Track live transverse amplitude and centered energy on the same flight.")
    parser.add_argument("--wall", choices=("live", "frozen-axial", "frozen-solid"), default="live",
                        help="Select the exact live flight or a separately labeled frozen reference.")
    parser.add_argument("--record-carrier", action="store_true",
                        help="Save raw complex detector amplitudes for signed reference comparisons.")
    probe = parser.add_mutually_exclusive_group()
    probe.add_argument("--exit-probe", action="store_true",
                       help="Read two raw exit planes of the same live history.")
    probe.add_argument("--transfer-probe", action="store_true",
                       help="Compare an outgoing free C19 propagation of the raw exit tone to the screen.")
    probe.add_argument("--broadband-probe", action="store_true",
                       help="Propagate an entire exit history before using the same screen receiver.")
    args = parser.parse_args()
    if args.scale < 1 or args.threads < 1:
        parser.error("Use positive scales and thread counts.")
    if args.wall != "live" and args.amplitude_audit:
        parser.error("The coupled energy audit is for the live wall.")
    run(args.scale, args.threads, args.density_preserving_launch,
        exit_probe=args.exit_probe, transfer_probe=args.transfer_probe, broadband_probe=args.broadband_probe,
        amplitude_audit=args.amplitude_audit, wall=args.wall, record_carrier=args.record_carrier)
