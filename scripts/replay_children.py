#!/usr/bin/env python3
"""Replay the child table in a private directory under the pinned Lake environment."""
import argparse
from pathlib import Path
import os
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
STAGES = ("ChildParents", "ChildColumns", "ChildAssignments",
          "ChildExact", "ChildDirection", "ChildCensus", "QuarterCensus")


def replay(modules, out, env):
    env = dict(env, LEAN_PATH=os.pathsep.join([str(out), env["LEAN_PATH"]]),
               LEAN_NUM_THREADS="1")
    for name in modules:
        print("Checking", name, flush=True)
        subprocess.run(["lean", "-j1", "--root=checks", "-DautoImplicit=false",
                        "-DwarningAsError=true", "-o", str(out / (name + ".olean")),
                        "checks/" + name + ".lean"], cwd=ROOT, env=env, check=True)
    subprocess.run(["leanchecker", "--verbose", *modules], cwd=ROOT, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--example", action="store_true",
                        help="only check the worked contacts and controls")
    opts = parser.parse_args()
    if not opts.example:
        subprocess.run([sys.executable, "-B", "scripts/child_grid.py", "--check"],
                       cwd=ROOT, check=True)
    targets = ["Observation", "Tally", "Refit"]
    if not opts.example:
        targets.extend(["Batch", "Seeds", "Columns", "ChildData"])
    subprocess.run(["lake", "build", *["+CollatzMarks.Mixed." + name for name in targets]],
                   cwd=ROOT, check=True)
    paths = subprocess.check_output(["lake", "env", sys.executable, "-c",
                                     "import os; print(os.environ['LEAN_PATH'])"],
                                    text=True, cwd=ROOT).strip()
    env = dict(os.environ, LEAN_PATH=paths)
    modules = ("ChildExample", "QuarterClient") if opts.example else STAGES
    with tempfile.TemporaryDirectory(prefix="child-grid-") as dest:
        replay(modules, Path(dest), env)
    print("Verified", len(modules), "module(s).", flush=True)


if __name__ == "__main__":
    main()
