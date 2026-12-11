# What a one-cut run leaves behind

The ordinary map halves an even integer and sends an odd integer `n` to `3n + 1`. In a marked history, a transition with mark `k` means `3n + 1 = 2^k m` with `m` odd. Counts of **ordinary steps** below include the odd update and each halving.

## Reading the factors of three

Suppose a run of `r` one-cuts starts at `m` and ends at `z`. At one such transition from `u` to `v` we have `2(v + 1) = 3(u + 1)`. Over the run this gives

```text
2^r (z + 1) = 3^r (m + 1).
```

Consequently, for every natural `s`, **`3^(r+s)` divides `z+1` exactly when `3^s` divides `m+1`**. If the run follows a mark `k`, then `2^k m ≡ 1 (mod 3)`. An even `k` gives `m ≡ 1 (mod 3)`, so exactly `r` factors of three occur in `z+1`. An odd `k` gives `m ≡ 2 (mod 3)`, so at least one extra factor occurs. [Lean proofs](../CollatzMarks/Returns.lean#L11)

| Prior mark | Odd states (arrows have marks shown) | Shifted endpoint |
| --- | --- | --- |
| 2 | 9 →₂ 7 →₁ 11 →₁ 17 | 18 = 2 · 3² |
| 3 | 61 →₃ 23 →₁ 35 →₁ 53 | 54 = 2 · 3³ |

The following multi-cut can erase that count. At 17 the next mark is two and the next odd state is 13, whose successor 14 has no factor of three. The recorded count belongs to the run just spent.

## Where a run ends

If an odd start `n ≡ 3 (mod 4)`, write `n + 1 = 2^(r+1) u` with `u` odd and `r ≥ 1`. Spending its one-cuts reaches `z = 2 · 3^r u − 1`. This endpoint is 1 modulo 4 and 2 modulo 3, hence **5 modulo 12**. Even starts above one descend by halving. A start `4q+1 > 1` descends in three ordinary steps to `3q+1`. Strong induction proves that **every positive start reaches 1 or a member of the return class 5 modulo 12**. [Entry theorem](../CollatzMarks/Returns.lean#L105)

Entry alone does not settle convergence. For a two-cut followed by `r` one-cuts from a start above one, the block finishes below its original start exactly when `r = 0`. Every positive `r` leaves it above. From 41, the first positive-time return to five modulo twelve takes eleven ordinary steps and reaches **161**. The ten intervening states also avoid 1. [Direction and first-return checks](../CollatzMarks/Returns.lean#L215)

## Two families that already return lower

A descending marked word from `n` to `z ≡ 5 (mod 12)` lifts to the same word from `n + 12 · 2^K q` to `z + 12 · 3^t q`, where `K` is the sum of the marks and `t` their count. The endpoint stays below the translated start. Both endpoint residues modulo 12 are preserved. [Lifting theorem](../CollatzMarks/Returns.lean#L157)

| Start, for every natural q | Marks | Ordinary steps | Smaller return |
| --- | --- | ---: | --- |
| 96q + 77 | [3] | 4 | 36q + 29 |
| 384q + 17 | [2, 3] | 7 | 108q + 5 |

Five modulo twelve accounts for 32 residue classes in a period of 384. These families cover residues 17, 77, 173, 269 and 365. For the remaining **27 residue classes modulo 384**, the open obligation is to reach 1 or a **smaller** member of the return class after a positive number of steps. Intermediate states may rise. Strong induction proves that this obligation is equivalent to the original unrestricted conjecture. Each class contains infinitely many starts. [Exact equivalence and count](../CollatzMarks/Returns.lean#L198)

## A start with a complete certificate

Take `n₀ = 466325`. Its first odd update is `1398976 = 64 · 21859`. Six halvings take it to the original specimen, which first visits 1 another 162 steps later. Thus the first visit from 466,325 is at ordinary step **169**.

The sequence `nₜ₊₁ = 64 nₜ + 21` is strictly increasing. Its defining equation is

```text
3 nₜ + 1 = 2^(6t+6) · 21859.
```

Every member reaches 21,859 at step `6t+7` and first reaches 1 at step `6t+169`. The next example, **29,844,821**, first reaches 1 after **175** steps. Every member is 53 modulo 96, so these examples lie among the remaining return residues. This proves a complete trajectory for every index in the family. [Family and first-hit proof](../CollatzMarks/StartingPoints.lean#L15)

For the unrestricted target, Lean also accepts a proof by least counterexample. Assuming failure, choose the least **return-class** start whose orbit avoids 1. Its residue lies outside both certified progressions. All smaller return-class starts converge, so every later checkpoint on its orbit is at least as high as the original one. Visiting any start with a complete convergence certificate would make the putative counterexample converge too. Ruling out this starting state would settle the conjecture. [Exact hypothesis and both directions](../CollatzMarks/StartingPoints.lean#L77)

## Verification

The verification driver matches the Python fixture, builds the project and audit module, checks all 59 named declarations, and runs the bundled kernel checker. At the pinned Formal Conjectures types, the optional client accepts an unconditional existential hitting-time witness for every member of the 21,859 predecessor family. It also accepts the least-counterexample equivalence and the explicitly conditional contradiction proof. Its negative controls reject a single-orbit witness and a conditional implication alone at the universal target. The pinned benchmark's two open declarations use `sorryAx`. The project results use only axioms from `propext`, `Classical.choice` and `Quot.sound`. [Audit](../CollatzMarks/Audit.lean) · [Benchmark client](../checks/AgainstUpstream.lean)

On Dust, the separate Lean4Lean checker built from commit `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3` with the project's Lean 4.33.1 replayed 355 project declarations from their compiled imports. Replaying the full audit module from an empty environment checked **254,151 declarations**, including the project and its imported dependencies. The two counts refer to overlapping environments. [Checker source and replay modes](https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/Lean4Lean/Replay.lean#L284)

To repeat the extra check, build `lean4lean` at that commit with `ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 lake build lean4lean`, then run this command from the Collatz checkout.

```sh
lake build CollatzMarks.Audit
lake env /path/to/lean4lean/.lake/build/bin/lean4lean --fresh CollatzMarks.Audit
```
