"""Exact integer V3.7 kicks on the prepared both-open grid.

The launch here is seeded from the existing floating-point diagnostic.
This measures fixed-point cost and state caps. The launch itself still
requires a separate high-precision enclosure before a certified flight.
"""

import argparse
import json
import time
from fractions import Fraction

import numpy as np

from layered_wall_adjoint_probe import compiled_step, initial_flight
from layered_wall_initial_enclosure import c19_integer


def multiply(a, b, conjugate_first=False):
    ar, ai = a
    br, bi = b
    if conjugate_first:
        return ar*br + ai*bi, ar*bi - ai*br
    return ar*br - ai*bi, ar*bi + ai*br


def lattice_load(pair):
    return tuple(c19_integer(component) for component in pair)


def rounded_quotient(values, denominator):
    # Nearest integer, with exact ties rounded toward +infinity.
    return (2*values + denominator) // (2*denominator)


def rounded_scaled(values, odd, shift):
    # Quotient by odd * 2**shift. Discarding the low bits before the
    # remaining integer division gives the same ties-up rounding.
    return ((values >> (shift-1)) + odd) // (2*odd)


def kick(now, bits, selected=np.s_[:, :]):
    scale_squared = 1 << (2*bits)
    p, b, c, v = now
    area = tuple(a - d for a, d in zip(multiply(c, b), multiply(v, p)))
    g = tuple(component[selected] for component in lattice_load(area))
    clock_load = tuple(component[selected] for component in lattice_load(c))
    signal_load = tuple(component[selected] for component in lattice_load(v))
    p, b, c, v = (tuple(component[selected] for component in pair) for pair in now)
    m = p[0]**2 + p[1]**2 + b[0]**2 + b[1]**2
    r = c[0]**2 + c[1]**2 + v[0]**2 + v[1]**2
    well_numerator = 3*(r - 361*scale_squared)**5
    area_products = [multiply(pair, g, conjugate_first=True) for pair in (v, c, b, p)]
    result = []
    for coordinate in range(2):
        a_v, a_c, a_b, a_p = (pair[coordinate] for pair in area_products)
        pr, br, cr, vr = (pair[coordinate] for pair in (p, b, c, v))
        clock_cubic = 361*(m*cr+(clock_load[coordinate] << (2*bits+1)))+2*a_b
        signal_cubic = 361*(m*vr+(signal_load[coordinate] << (2*bits+1)))-2*a_p
        result.append((
            rounded_scaled(361*(m+r)*pr - 2*a_v, 361, 2*bits+14),
            rounded_scaled(361*(m+r)*br + 2*a_c, 361, 2*bits+14),
            rounded_scaled(
                ((19**6*clock_cubic) << (8*bits)) + well_numerator*cr, 19**8, 10*bits+14),
            rounded_scaled(
                ((19**6*signal_cubic) << (8*bits)) + well_numerator*vr, 19**8, 10*bits+14),
        ))
    return np.array(result, dtype=object).swapaxes(0, 1)


def fixed_point(state, bits):
    def convert(value):
        num, den = float(value).as_integer_ratio()
        return rounded_quotient(num << bits, den)
    result = np.empty((4, 2, *state.shape[1:3]), dtype=object)
    for i in range(4):
        for j, component in enumerate((state[i, :, :, 0].real, state[i, :, :, 0].imag)):
            result[i, j] = np.frompyfunc(convert, 1, 1)(component)
    return result


def to_complex(grid, bits):
    """Diagnostic conversion, entirely downstream of the integer update."""
    divide = np.frompyfunc(lambda value: value / (1 << bits), 1, 1)
    return divide(grid[:, 0]).astype(float) + 1j*divide(grid[:, 1]).astype(float)


def compare_caps(grid, bits):
    sq = grid[:, 0]**2 + grid[:, 1]**2
    scale_squared = 1 << (2*bits)
    limits = (2299, 99, 1899, 99)
    return all(int(values.max())*10000 <= scale_squared*limit**2
               for values, limit in zip(sq, limits)) and (
                   int(sq[2].min())*10000 >= scale_squared*701**2)


def check_rational_kick():
    rng = np.random.default_rng(37)
    bits = 21
    s = 1 << bits
    state = rng.integers(-20*s, 20*s, size=(4, 2, 3, 4)).astype(object)
    rounded = kick(state, bits)

    def read(field, i, j):
        return tuple(Fraction(state[field, d, i % 3, j % 4], s) for d in range(2))

    def wedge(i, k):
        cb = multiply(read(2, i, k), read(1, i, k))
        vp = multiply(read(3, i, k), read(0, i, k))
        return tuple(a-b for a, b in zip(cb, vp))

    def bond(f, i, j):
        neighbors = [(u, v, 4 if u*v == 0 else 1)
                     for u in (-1, 0, 1) for v in (-1, 0, 1) if u or v]
        return tuple(sum(w*(f(i, j)[d]-f(i+u, j+v)[d]) for u, v, w in neighbors) for d in range(2))

    for i, j in np.ndindex((3, 4)):
        p, b, c, v = (read(k, i, j) for k in range(4))
        m, r = sum(x*x for x in p+b), sum(x*x for x in c+v)
        well = m + Fraction(3, 19**8)*(r-361)**5
        g = bond(wedge, i, j)
        c_load = bond(lambda x, y: read(2, x, y), i, j)
        v_load = bond(lambda x, y: read(3, x, y), i, j)
        edge_terms = [multiply(g, (field[0], -field[1])) for field in (v, c, b, p)]
        for d in range(2):
            forces = ((m+r)*p[d]-Fraction(2, 361)*edge_terms[0][d],
                      (m+r)*b[d]+Fraction(2, 361)*edge_terms[1][d],
                      well*c[d]+2*c_load[d]+Fraction(2, 361)*edge_terms[2][d],
                      well*v[d]+2*v_load[d]-Fraction(2, 361)*edge_terms[3][d])
            for field, force in enumerate(forces):
                if abs(force/16384-Fraction(rounded[field, d, i, j], s)) > Fraction(1, 2*s):
                    raise ArithmeticError("A dyadic kick escaped the exact half-unit rounding bound.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=192)
    parser.add_argument("--updates", type=int, default=1)
    parser.add_argument("--benchmark-slab", action="store_true")
    args = parser.parse_args()
    if args.bits < 16 or args.updates < 1:
        parser.error("Use at least 16 precision bits and one update.")
    check_rational_kick()
    rng = np.random.default_rng(37)
    trials = rng.integers(-(1 << 62), 1 << 62, size=200).astype(object)
    for den in (361, 19**8):
        for exponent in (1, 15, 51):
            np.testing.assert_array_equal(rounded_scaled(trials, den, exponent),
                                          rounded_quotient(trials, den << exponent))
    before, current, dt, *_ = initial_flight((19,))
    old_integer, integer = fixed_point(before, args.bits), fixed_point(current, args.bits)
    # Sample a slab intersecting all three planes for the high-precision cost probe.
    selected = np.s_[57:72, 96:128] if args.benchmark_slab else np.s_[:, :]
    start = time.perf_counter()
    kick_seconds = 0.0
    passed = compare_caps(integer, args.bits)
    for _ in range(args.updates):
        kick_start = time.perf_counter()
        force = kick(integer, args.bits, selected)
        kick_seconds += time.perf_counter() - kick_start
        index = (slice(None), slice(None), *selected)
        update = 2*integer[index] - old_integer[index] - force
        double_update = compiled_step(before, current, dt)
        difference = double_update[:, selected[0], selected[1], 0] - to_complex(update, args.bits)
        if args.benchmark_slab:
            break
        old_integer, integer = integer, update
        before, current = current, double_update
        passed &= compare_caps(integer, args.bits)
    print(json.dumps({
        "bits": args.bits, "sites_per_kick": int(update.shape[2]*update.shape[3]),
        "updates": 1 if args.benchmark_slab else args.updates,
        "seconds": time.perf_counter() - start,
        "kick_seconds": kick_seconds,
        "reference_caps_passed": passed, "max_double_difference": float(np.max(abs(difference))),
    }))


if __name__ == "__main__":
    main()
