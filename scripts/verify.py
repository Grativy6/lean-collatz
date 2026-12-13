#!/usr/bin/env python3
"""Replay the checked Collatz workbench. Pass --upstream for the independent target-type test."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = "257e56652a37ca1bc24f201bb6eb248e558ab8c3"
REFERENCE_FILES = {
    "FormalConjectures/Wikipedia/CollatzConjecture.lean": "c121a7ed13bebf8e11ffcc7093bd8ab0a03ba779",
    "FormalConjectures/ErdosProblems/1135.lean": "ca327a9626151c21047e1ee0659bf910fa46bdf6",
}


def check_reference(checkout):
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
    if revision != REFERENCE:
        raise SystemExit(f"Expected Formal Conjectures at {REFERENCE}, found {revision}")
    for path, expected in REFERENCE_FILES.items():
        source = (checkout / path).read_bytes().replace(b"\r\n", b"\n")
        header = b"blob " + str(len(source)).encode() + b"\0"
        if hashlib.sha1(header + source).hexdigest() != expected:
            raise SystemExit(f"Unexpected benchmark contents at {path}")

    subprocess.run(["lake", "build", "+FormalConjectures.ErdosProblems.«1135»"], cwd=checkout, check=True)
    probe = "import json, os, shutil; print(json.dumps([shutil.which('lean'), os.environ['LEAN_PATH']]))"
    output = subprocess.check_output(["lake", "env", sys.executable, "-c", probe], cwd=checkout, text=True)
    lean, search_path = json.loads(output)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(ROOT / ".lake/build/lib/lean"), search_path])
    subprocess.run([lean, "-DwarningAsError=true", str(ROOT / "checks/AgainstUpstream.lean")],
                   cwd=checkout, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch-cache", action="store_true",
                        help="fetch prebuilt Mathlib modules imported by this project")
    parser.add_argument("--upstream", type=Path, help="path to the pinned Formal Conjectures checkout")
    args = parser.parse_args()

    replay = subprocess.check_output([sys.executable, "scripts/check_marks.py"], cwd=ROOT)
    expected = json.loads((ROOT / "receipts/python-preflight.json").read_text(encoding="utf-8"))
    if json.loads(replay) != expected:
        raise SystemExit("Python replay differed from the supplied preflight receipt.")
    print("Finite Python preflight matches the supplied receipt.", flush=True)

    for reader in ("short_return", "meeting_cost", "long_return", "fixed_meeting",
                   "rise_price", "fixed_rise", "exit_budget", "pair_map", "interval_map",
                   "after_turn", "arrival", "mixed_hints", "child_grid", "read_climbs", "read_prefixes",
                   "whole_addresses", "phase_floor", "clock_intersection", "side_step",
                   "shorter_clocks", "first_158", "allowance", "direct_spectrum", "moving_cut",
                   "fourth_cut", "six_step", "seventh_tick", "neighbor"):
        subprocess.run([sys.executable, "-B", f"scripts/{reader}.py", "--check"],
                       cwd=ROOT, check=True)

    if args.fetch_cache:
        imports = set()
        for source in (ROOT / "CollatzMarks").rglob("*.lean"):
            for line in source.read_text(encoding="utf-8").splitlines():
                if line.startswith("import Mathlib."):
                    imports.add(line.split()[1])
        subprocess.run(["lake", "exe", "cache", "get", *sorted(imports)], cwd=ROOT, check=True)

    subprocess.run(["lake", "build", "CollatzMarks", "CollatzMarks.Audit"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "CollatzMarks/Audit.lean"],
                   cwd=ROOT, check=True)
    # The bundled checker schedules a task per module. Bound peak memory on portable replays.
    checker_env = {**os.environ, "LEAN_NUM_THREADS": "1"}
    subprocess.run(["lake", "env", "leanchecker", "--verbose", "CollatzMarks"],
                   cwd=ROOT, env=checker_env, check=True)
    for client in ("Certificate", "AlternateClient", "RiseClient", "FixedRiseClient", "ExitClient",
                   "PairMapClient", "IntervalClient", "AfterTurnClient", "FirstCheckpoint",
                   "ArrivalClient", "MixedClient", "RelayClient", "PhaseClient", "WordClient",
                   "JumpClient", "ChildExample", "QuarterClient", "SpectrumClient", "EntranceClient", "DepthClient",
                   "SecondClient", "HalvingClient", "SpareClient", "BeyondClient", "FiveExitClient",
                   "ForkClient", "MinusFiveClient", "GuestClient", "BridgeClient",
                   "ClimbClient", "ExactCount", "LocalFloorClient", "HorizonClient", "SideClient",
                   "ClockGapClient", "First158Client", "AllowanceClient", "DirectSpectrum", "MovingCutClient",
                   "SixTicks", "FourthClient", "FifthClient", "SeventhClient", "NeighborClient"):
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", f"checks/{client}.lean"],
                       cwd=ROOT, check=True)
    if args.upstream:
        check_reference(args.upstream.resolve())


if __name__ == "__main__":
    main()
