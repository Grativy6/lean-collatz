# Collatz Marks

A small independent research workbench for the ordinary Collatz conjecture, motivated by Christopher D. Pang's idea of carrying the mark left by a cut. Prepared with Hearthline, 11 December 2026.

**Start with [BUILD-KEY.md](BUILD-KEY.md).** The universal conjecture is open in this workbench. No Lean kernel certificate has yet been produced; the Lean source is a candidate for the first build on Dust. [Target pins](TARGETS.md) · [Mathematical starting results](docs/MARKED-CUTS.md) · [Finite replay receipt](receipts/python-preflight.json).

## Run

Python 3.10+ (standard library only):

```sh
python scripts/check_marks.py
```

With Elan/Lean installed and network access to the pinned dependencies:

```sh
lake update
lake exe cache get
lake build
lake env lean CollatzMarks/Audit.lean
```

The first build is deliberately a small proof-draft module: the exact ordinary step, the descent reduction, the lifted cut equation and the defect-transport identity. Further marked-word proofs belong in subsequent commits. Check the actual compiler output and `#print axioms` before describing any theorem as kernel-verified. Preserve the resolved `lake-manifest.json` on the first successful dependency setup.

## Repository

The scaffold is initialized locally with an initial commit; no remote is created. To publish, choose a GitHub repository name and visibility, create an empty repository, then set its remote and push. No publication or license decision has been made on Chris's behalf.

## Attribution

Chris Pang supplied the research direction, the marked-cut viewpoint, the 21859 specimen, and the challenge to investigate the full conjecture. Hearthline assisted in deriving and organizing the preliminary arguments and preparing this scaffold. The standard Collatz map and prior 2-adic/parity-vector theory belong to their established literature. No priority claim or manuscript adoption is made by this draft.
