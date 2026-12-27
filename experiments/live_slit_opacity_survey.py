"""Measure native axial transmission through sealed force-balanced C19 layers."""

import json

import numpy as np

from live_slit_controls import step
from live_slit_wall_comparison import (
    LAUNCH, WALL, balance_chi, incident_carrier, packet_geometry, projected_difference,
)


def axial_difference(field):
    """Exact projected C19 difference for transversely uniform fields."""
    return 12*field - 6*(np.roll(field, 1, axis=0) + np.roll(field, -1, axis=0))


def survey():
    dt = 1/64
    k, omega, speed = packet_geometry(dt)
    slabs = [(22., tuple(range(count))) for count in (1, 2, 3, 4, 6, 8, 12)]
    stacks = [
        (matter, tuple(range(0, pitch*count, pitch)))
        for matter in (18., 22., 27.)
        for pitch in (3, 4, 5, 6, 7, 8)
        for count in (3, 5)
    ]
    configurations = slabs + stacks
    x = np.arange(428)[:, None, None]
    matter = np.concatenate(
        [np.zeros_like(x, dtype=float)]
        + [level*np.isin(x, WALL + np.array(planes)) for level, planes in configurations],
        axis=2,
    )
    radii = [
        balance_chi(np.broadcast_to(matter[:, 0, shot, None], (len(x), 4)))[0][:, 0]
        for shot in range(matter.shape[2])
    ]
    radius = np.stack(radii, axis=-1)[:, None, :]
    now = np.stack((
        matter, np.zeros_like(matter), radius,
        np.broadcast_to(incident_carrier(x, 0, .05, k, speed), matter.shape),
    )).astype(complex)
    old = now.copy()
    old[3] = incident_carrier(x, -dt, .05, k, speed)
    cosine = 1 - dt**2*(matter**2 + radius**2)/2
    old[0] *= cosine - 1j*np.sqrt(1 - cosine**2)
    np.testing.assert_allclose(axial_difference(radius), projected_difference(radius), atol=1e-12)

    screen = np.array([WALL + max(planes) + 100 for _, planes in configurations])
    shots = np.arange(1, matter.shape[2])
    arrival = (screen-LAUNCH)/speed
    tone = np.zeros((2, len(shots)), dtype=complex)
    square_integral = np.zeros_like(tone.real)
    peak = np.zeros(matter.shape[2])
    for layer in range(round((max(arrival)+13)/dt)+1):
        time = layer*dt
        # Pair each wall with the open shot at that wall's actual detector.
        observed = np.stack((now[3, screen, 0, shots], now[3, screen, 0, 0]))
        weight = np.maximum(1 - ((time-arrival)/7)**2, 0)**2
        tone += dt*weight*np.exp(1j*omega*time)*observed
        square_integral += dt*(np.abs(time-arrival) <= 12)*np.abs(observed)**2
        peak = np.maximum(peak, np.max(np.abs(now), axis=(0, 1, 2)))
        old, now = now, step(old, now, dt, difference=axial_difference)

    return [
        {
            "matter": level, "planes": planes, "carrier_amplitude_ratio": float(amplitude),
            "signal_square_integral_ratio": float(power), "max_field_amplitude": float(maximum),
        }
        for (level, planes), amplitude, power, maximum in zip(
            configurations, abs(tone[0])/abs(tone[1]),
            square_integral[0]/square_integral[1], peak[1:],
        )
    ]


if __name__ == "__main__":
    print(json.dumps(survey(), indent=2))
