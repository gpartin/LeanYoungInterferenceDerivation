"""Check dyadic lower and upper force barriers for the layered V3.7 wall."""

import argparse
import json

import numpy as np
from scipy.sparse import diags
from scipy.sparse.linalg import splu, spsolve

from live_slit_wall_comparison import balance_chi, material_masks, sheet_matrix


SHAPE = (390, 224)
PLANES = (0, 5, 10)
SCALE = 1 << 44


def c19_integer(values):
    """Projected C19 difference with exact integer arithmetic on this range."""
    first = np.roll(values, 1, axis=0)
    last = np.roll(values, -1, axis=0)
    adjacent = first + last
    return (
        20 * values - 4 * (adjacent + np.roll(values, 1, axis=1) + np.roll(values, -1, axis=1))
        - np.roll(adjacent, 1, axis=1) - np.roll(adjacent, -1, axis=1)
    )


def force_numerators(matter, numerator, difference, scale, shift=0):
    """Clear the common positive denominator with Python integers."""
    spring_scale = 19**8 * scale**10
    reference = 361 * scale**2
    for p, n, lap in zip(matter.flat, numerator.flat, difference.flat):
        radius = int(n) + shift
        force = (int(p)**2 * radius + 2*int(lap)) * spring_scale
        yield force + 3 * (radius**2 - reference)**5 * radius


def check(matter, numerator, difference, shift, scale=SCALE):
    values = list(force_numerators(matter, numerator, difference, scale, shift))
    return min(values), max(values)


def enclosure(matter):
    radius, _, _ = balance_chi(matter)
    numerator = np.rint(SCALE * radius).astype(np.int64)
    difference = c19_integer(numerator)
    minimum = int(numerator.min())
    maximum = int(numerator.max())
    shift = 1
    while minimum - shift >= 7*SCALE and maximum + shift <= 19*SCALE:
        lower = check(matter, numerator, difference, -shift)
        upper = check(matter, numerator, difference, shift)
        if lower[1] <= 0 <= upper[0]:
            return {
                "scale": SCALE, "shift": shift, "radius": shift/SCALE,
                "minimum_numerator": minimum, "maximum_numerator": maximum,
                "lower_max_force_numerator": str(lower[1]), "upper_min_force_numerator": str(upper[0]),
            }
        shift *= 2
    raise ArithmeticError("No uniform dyadic shift gave opposite force signs inside the comparison interval.")


def local_enclosure(matter):
    """Use a spatial correction to find barriers, then check both forces exactly."""
    scale = 1 << 51
    radius, _, _ = balance_chi(matter)
    numerator = np.rint(scale*radius).astype(np.int64)
    slope = matter**2 + 3*(radius**2-361)**4*(11*radius**2-361)/19**8
    operator = 2*sheet_matrix(matter.shape) + diags(slope.ravel(), format="csr")
    residual = np.fromiter(
        (abs(v)/(19**8*scale**11) for v in
         force_numerators(matter, numerator, c19_integer(numerator), scale)),
        dtype=float, count=numerator.size,
    )
    # The sparse solve only proposes a shape. Exact signs below accept or reject it.
    proposed = spsolve(operator, residual+(41 + slope.ravel()/2)/scale).reshape(matter.shape)
    for multiplier in (1, 2, 4, 8):
        shift = np.ceil(multiplier*scale*proposed).astype(np.int64)
        lower = numerator-shift
        upper = numerator+shift
        if int(shift.min()) < 0 or int(lower.min()) < 7*scale or int(upper.max()) > 19*scale:
            continue
        low_check = check(matter, lower, c19_integer(lower), 0, scale)
        high_check = check(matter, upper, c19_integer(upper), 0, scale)
        if low_check[1] <= 0 <= high_check[0]:
            return {
                "scale": scale, "shift": int(shift.max()), "radius": float(shift.max()/scale),
                "lower_max_force_numerator": str(low_check[1]),
                "upper_min_force_numerator": str(high_check[0]),
            }
    raise ArithmeticError("The local radius correction did not pass the exact axial-force checks.")


def refined_enclosure(matter, bits, target_bits, iterations):
    """Propose refinements in double precision and check the barriers exactly."""
    scale = 1 << bits
    shift = 1 << (bits-target_bits)
    radius, _, _ = balance_chi(matter)
    numerator = np.frompyfunc(lambda value: int(round(value * 2**50)) << (bits-50), 1, 1)(radius)
    slope = matter**2 + 3*(radius**2-361)**4*(11*radius**2-361)/19**8
    operator = (2*sheet_matrix(matter.shape) + diags(slope.ravel(), format="csr")).tocsc()
    linear_solve = splu(operator)
    correction_denominator = 19**8 * scale**10
    for iteration in range(iterations + 1):
        difference = c19_integer(numerator)
        residual = list(force_numerators(matter, numerator, difference, scale))
        residual_bits = max(abs(value).bit_length() for value in residual)
        # Check exact signs once the residual is near or below the target.
        if residual_bits < correction_denominator.bit_length() + shift.bit_length() + 8:
            lower = check(matter, numerator, difference, -shift, scale)
            upper = check(matter, numerator, difference, shift, scale)
            if lower[1] <= 0 <= upper[0]:
                if numerator.min()-shift < 7*scale or numerator.max()+shift > 19*scale:
                    raise ArithmeticError("The refined barriers escaped the proved comparison interval.")
                return {"precision_bits": bits, "radius_power_of_two": -target_bits,
                        "refinements": iteration, "integer_force_signs_passed": True}
        rhs = np.fromiter((value/(1 << residual_bits) for value in residual), dtype=float,
                          count=numerator.size)
        correction = linear_solve.solve(rhs)

        def scaled_correction(value):
            amount, denominator = value.as_integer_ratio()
            den = denominator * correction_denominator
            return ((amount << (residual_bits+1)) + den) // (2*den)

        rounded = np.frompyfunc(scaled_correction, 1, 1)(correction).reshape(matter.shape)
        numerator = numerator-rounded
    raise ArithmeticError("The refined proposal did not pass the exact force signs.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local", action="store_true", help="Use a spatially varying comparison radius.")
    parser.add_argument("--precision-bits", type=int, help="Use exact dyadic refinement for the both-open wall.")
    parser.add_argument("--target-bits", type=int, default=160)
    parser.add_argument("--refinements", type=int, default=12)
    options = parser.parse_args()
    check_wall = local_enclosure if options.local else enclosure
    masks = material_masks(SHAPE, PLANES)
    if options.precision_bits is not None:
        if not 50 <= options.target_bits < options.precision_bits:
            parser.error("Require 50 <= target bits < precision bits.")
        receipt = refined_enclosure(22*masks[:, :, 0], options.precision_bits, options.target_bits,
                                    options.refinements)
        print(json.dumps({"shot": "both-open", **receipt}), flush=True)
        return
    for name, shot in (("both-open", 0), ("left-open", 1), ("right-open", 2)):
        receipt = check_wall(22*masks[:, :, shot])
        print(json.dumps({"shot": name, **receipt}), flush=True)


if __name__ == "__main__":
    main()
