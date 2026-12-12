# When the input bits run out

Take **4,715,177**, the start at index 1 in `236201 + 4478976 k`. Run the shortcut map. It halves an even number, and takes an odd number to `(3x+1)/2`. Write a 1 for an odd input and a 0 for an even input.

| Shortcut position | Value | Eleven readings | Next value after those readings | Twelfth reading |
| ---: | ---: | --- | ---: | :---: |
| 77 | 3,415 | `11100010101` | 1,217 | 1 |
| 145 | 1,367 | `11100010101` | 488 | 0 |

The original values differ by **2,048**, exactly one unit in the twelfth binary place. Lean checks a general rule behind the coincidence. Two positive inputs give the same first L shortcut parities exactly when they agree modulo `2^L`. The parities are a reversible encoding of those low bits. Once both values fit in L bits, equal windows force equal integers. [Carry and observation proof](../CollatzMarks/Carry.lean) · [Independent two-position client](../checks/CycleControls.lean)

## The carry left by the last bit

Fix an address a and write `n = a + 4478976k`. Let C be the state at step `11+d` obtained by using only the low d bits of k. With u odd steps so far, the true current state is exactly

```text
C + 3^u × 2187 × floor(k / 2^d).
```

When d reaches the bit length of k the extra term vanishes permanently. The carry C can still be large. At k = 1 it is **67,975,240** at step 12. The remaining trajectory visits 162 different states before returning to a state it has already seen. Relative to that carry, step 160 is 2, step 161 is 1 and step 162 is 2 again.

## What must a reader remember?

A sender may stop anywhere on one fixed path and send one label. The receiver knows the agreed path and decoder, and can ask for the parity any number of steps *after the stop*. It receives no absolute position or other hint. The question is the entire remaining sequence of parities.

One label can cover two positions exactly when their current states agree. Different states disagree on some finite parity window. Conversely, once the states agree all future states agree. The minimum number of labels is therefore the number of distinct states. A deterministic machine with no further input can attain it by storing the current position up to the first repeat, then linking back to the matching earlier position. [Proof of the exact equivalence](../CollatzMarks/PhaseCode.lean)

The distinction matters on the example. **One bit** selects between two possible replies about reading 12. **Eight fixed-width bits** identify the future at any of the 162 positions after the input is exhausted. The codebook, computation and original description are separate costs.

## A test on one fixed natural number

Let u(t) count odd inputs to the first t shortcuts. Each even step contributes a factor of 1/2 to the leading multiplier and each odd step contributes 3/2. So the multiplier is `3^u(t) / 2^t`.

Room B proved a dichotomy. On a nonrepeating path this multiplier eventually exceeds every fixed bound. Once a state repeats the multiplier tends to zero. The proof counts visits of one injective path below each height. After 13r shortcuts, inputs with at most 8r odd updates have distinct images below `6561^r` when the inputs are below `8192^r`. High-score inputs occupy at most another `6561^r` slots. Summing the resulting rounding bounds gives the uniform estimate in [Sparse.lean](../CollatzMarks/Sparse.lean).

Combining that proof with the reader gives `Carry.finite_iff`. Take the same k at every round and read the multiplier at times `203 + 32b`. A finite machine can emit the whole parity sequence exactly when arbitrarily late samples lie below or equal to a single fixed ceiling A ≥ 1. This permits any eventual cycle. It does not identify the cycle.

For convergence, the [checked cycle bound](CYCLE-GATE.md) makes the threshold precise. A positive start reaches 1 exactly when **some tail** can be represented with fewer than 15,241 labels. On a hypothetical failure, the first 15,241 positions must already be distinguishable using a finite lookahead of b + 8,915 parity readings, where the starting carry fits in b bits. The bound concerns exact deterministic parity prediction with the declared inputs. It makes no assertion about the size of arbitrary programs.

## Replay

From the checkout, after the standard build, run

```sh
python3 -B scripts/phase_reader.py --check
python3 -B scripts/phase_reader.py --index 1 --limit 161
python3 -B scripts/phase_reader.py --pair
python3 -B scripts/phase_reader.py --board
lake env lean -DwarningAsError=true checks/CycleControls.lean
```

The 161-step run has not yet observed the return. The reader reports a lower bound until the repeat is visible. The two board commands emit the eleven-reading example and the 162-position example for the optional CLEAN PEACHES reader. Each board's claims can be replayed in Lean without installing that reader.
