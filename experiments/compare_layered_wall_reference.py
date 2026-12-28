"""Compare two separately recorded raw carriers on the same Young screen."""

import argparse
import codecs
import json
from pathlib import Path

import numpy as np


def read_receipt(path, phase):
    data = path.read_bytes()
    encoding = "utf-16" if data.startswith((codecs.BOM_UTF16_LE, codecs.BOM_UTF16_BE)) else "utf-8-sig"
    for line in data.decode(encoding).splitlines():
        if line.startswith("{"):
            row = json.loads(line)
            if row["phase"] == phase:
                return row
    raise ValueError(f"{path} has no {phase!r} receipt.")


def compare(live_path, reference_path):
    live_prepared = read_receipt(live_path, "prepared")
    ref_prepared = read_receipt(reference_path, "prepared")
    if live_prepared.pop("wall") != "live" or ref_prepared.pop("wall") == "live":
        raise ValueError("Compare an exact live receipt with a held-wall reference.")
    if live_prepared != ref_prepared:
        raise ValueError("The two shots did not share the same preparation.")
    live = read_receipt(live_path, "screen")
    reference = read_receipt(reference_path, "screen")
    if live["offsets"] != reference["offsets"] or live["updates"] != reference["updates"]:
        raise ValueError("The two screens used different sampling.")
    offsets = np.asarray(live["offsets"])
    a = np.asarray(live["carrier_real"])+1j*np.asarray(live["carrier_imag"])
    q = np.asarray(reference["carrier_real"])+1j*np.asarray(reference["carrier_imag"])
    defect = a-q
    sample_points = (0, 18, 19, 20)
    if not all(point in offsets for point in sample_points):
        raise ValueError("A required fringe comparison point is missing.")
    center, lower, dark, upper = (live["offsets"].index(point) for point in sample_points)
    center_power = abs(a[center])**2
    if not center_power > 0:
        raise ValueError("The live center has no usable carrier power.")
    core = abs(offsets) <= 40
    margins = []
    for bright, ratio in ((center, .02), (lower, 1.), (upper, 1.)):
        frozen_margin = ratio*abs(q[bright])**2-abs(q[dark])**2
        linear = 2*(ratio*(q[bright].conjugate()*defect[bright]).real
                    -(q[dark].conjugate()*defect[dark]).real)
        unsigned_loss = 2*(ratio*abs(q[bright]*defect[bright])+abs(q[dark]*defect[dark]))
        dark_cost = abs(defect[dark])**2
        margins.append({
            "bright_offset": int(offsets[bright]),
            "frozen_margin": frozen_margin/center_power,
            "signed_lower_bound": (frozen_margin+min(0, linear)-dark_cost)/center_power,
            "unsigned_lower_bound": (frozen_margin-unsigned_loss-dark_cost)/center_power,
            "live_margin": (ratio*abs(a[bright])**2-abs(a[dark])**2)/center_power,
        })
    return {
        "scale": live["scale"], "reference_wall": reference["wall"],
        "live_dark_power_fraction": live["power_at_offset_19"],
        "frozen_dark_power_fraction": reference["power_at_offset_19"],
        "center_defect_over_live_center": abs(defect[center])/abs(a[center]),
        "dark_defect_over_live_center": abs(defect[dark])/abs(a[center]),
        "max_defect_over_live_center": np.max(abs(defect[core]))/abs(a[center]),
        "complex_rms_defect_over_live_center": np.sqrt(np.mean(abs(defect[core])**2))/abs(a[center]),
        "margins_normalized_by_live_center_power": margins,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("live", type=Path)
    parser.add_argument("reference", type=Path)
    arguments = parser.parse_args()
    print(json.dumps(compare(arguments.live, arguments.reference), indent=2))
