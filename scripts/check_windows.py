"""Replay the optional Lean clients, using only temporary client outputs.

Run from a built checkout with "lake env python3 scripts/check_windows.py".
Add --clocks to include the 392,931-checkpoint exclusion at home(1).
"""

import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SHORT = ("TwoReceipts", "ExactCount")
CLOCKS = ("Fourth", "ThreeReadings", "FirstAt55", "FirstClockBoard", "NoShortWindow", "FirstGrid")


def replay(modules, work):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(work), env.get("LEAN_PATH", "")])
    env["LEAN_NUM_THREADS"] = "1"
    for name in modules:
        print("Checking", name, flush=True)
        subprocess.run(["lean", "-j1", "-DautoImplicit=false", "-DwarningAsError=true",
                        "--root=checks", "-o", str(work / (name + ".olean")),
                        "checks/" + name + ".lean"], cwd=ROOT, env=env, check=True)
    # Replay each module from its checked imports, one at a time.
    for name in modules:
        subprocess.run(["leanchecker", "--verbose", name], cwd=ROOT, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clocks", action="store_true", help="also run the longer first-meeting suite")
    args = parser.parse_args()
    modules = SHORT + (CLOCKS if args.clocks else ())
    with TemporaryDirectory(prefix="collatz-clients-") as tmp:
        replay(modules, Path(tmp))
    print(f"Replayed {len(modules)} clients. Temporary modules removed.")


if __name__ == "__main__":
    main()
