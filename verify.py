"""Build and audit this project, using the workspace package override when supplied."""

import re
import subprocess
import sys
from pathlib import Path


def main() -> None:
    root = Path(__file__).resolve().parent
    options = sys.argv[1:]
    subprocess.run(["lake", *options, "build"], cwd=root, check=True)
    report = subprocess.check_output(
        ["lake", *options, "env", "lean", "-DwarningAsError=true", "Audit.lean"],
        cwd=root,
        encoding="utf-8",
    )
    axiom_sets = re.findall(r"depends on axioms: \[([^\]]*)\]", report)
    if len(axiom_sets) + report.count("does not depend on any axioms") != 333:
        raise SystemExit("Expected 333 theorem axiom reports.")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for axiom_set in axiom_sets:
        unexpected = {axiom.strip() for axiom in axiom_set.split(",")} - allowed
        if unexpected:
            raise SystemExit(f"Unexpected axioms: {sorted(unexpected)}")
    print(report, end="")


if __name__ == "__main__":
    main()
