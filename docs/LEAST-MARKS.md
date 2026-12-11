# Where a least failing checkpoint could lie

A **checkpoint** is a positive integer congruent to 5 modulo 12. If any positive Collatz orbit misses 1, there is a least checkpoint whose orbit misses 1. Every smaller checkpoint then reaches 1. This lets us eliminate a whole arithmetic progression whenever a smaller checkpoint joins the same orbit. [Least-checkpoint principle](../CollatzMarks/StartingPoints.lean) · [Meeting orbits](../CollatzMarks/Ancestry.lean)

## Follow nine ordinary steps

Start at 233. Its successive odd states are **233 → 175 → 263 → 395 → 593**. The numbers of halvings after the odd updates are **2, 1, 1, 1**. Four odd updates and five halvings make nine ordinary steps. Translating this exact history gives the following families for every natural number `q`, including zero.

| Smaller checkpoint | Checkpoint it reaches | Marks | Ordinary steps |
| --- | --- | --- | ---: |
| `89 + 96q` | `101 + 108q` | 2, 1 | 5 |
| `137 + 192q` | `233 + 324q` | 2, 1, 1 | 7 |
| `233 + 384q` | `593 + 972q` | 2, 1, 1, 1 | 9 |

In the last row the starting checkpoint is smaller by `360 + 588q`. If the endpoint could miss 1, this smaller checkpoint would miss 1 too. That contradiction rules out the entire endpoint family as the **least** failure. [Three exact histories and their eliminations](../CollatzMarks/Ancestry.lean)

## Read the marks in both directions

Write `k` for the number of halvings after the first odd update, followed by `r` odd updates with one halving each. If the block starts at `n` and ends at `z`, the exact balance is

```text
2^(k+r) · (z+1) = 3^r · (3n+1+2^k).
```

If `k ≥ 3` and `r < k`, then `z < n`. If the one-run has ended at a state congruent to 1 modulo 4 and either `r > 0` or `k` is odd, the endpoint is a smaller checkpoint. In the other direction, seven factors of three in `z+1` at an odd state guarantee a smaller checkpoint ancestor of `z`. Combining forward and inverse comparisons shows that the first mark at a least failure must be **2, 3 or 5**. [Forward block](../CollatzMarks/BlockDescent.lean) · [Reverse block and first-mark proof](../CollatzMarks/Ancestry.lean)

## Count the surviving addresses

| Period | Necessary conditions for a least failure | Passing residues |
| ---: | --- | ---: |
| 2,048 | Outside 17 mod 128, and either 1 mod 8, 125 mod 128 or 2,037 mod 2,048 | 257 |
| 2,187 | 2 mod 3, outside 20 mod 27, 71 mod 81, 107 mod 243 and 2,186 mod 2,187 | 611 |

The periods are coprime. Lean checks both finite counts and proves that each pair has exactly one representative per common period. This leaves **157,027 residue classes modulo 4,478,976** passing the two tests. Each contains infinitely many starts. Some narrower families inside these classes already have their own proofs. [Predicates, counts and Chinese remainder proof](../CollatzMarks/MarkSieve.lean)

The nine-step family accounts for nine ternary labels per period, the residues congruent to 107 modulo 243. Each pairs with all 257 allowed binary labels. Crossing out that family removes **2,313** candidate addresses at once.

`collatz_iff_no_failing_address` gives the exact task for a proof by cases. For each passing residue `a`, rule out a least failure at `a + 4478976q` **for all natural `q`**. An alternative sufficient witness is a future state `x` with `16(x+1) ≤ n`. Every positive state meeting the orbit of a least failure `n` would have to satisfy `n+1 ≤ 16(x+1)`. [Equivalent return and dip criteria](../CollatzMarks/MarkSieve.lean)

## A boundary case and a limit of forward search

**7,289** passes both residue tests. Its successor 7,290 has exactly six factors of three, and Lean rules out every smaller checkpoint ancestor reaching 7,289 by a single block of one mark of at least two followed by one-cuts. Its first checkpoint return rises to **8,201** at step 5. At step 19 it reaches **3,893**, a smaller checkpoint. The same 19-step proof works for every `7289 + 49152q`, landing at `3893 + 26244q`. [Boundary case and later return](../CollatzMarks/MarkLimits.lean)

For every finite step budget `T`, there is a start passing both tests that avoids the proposed sixteenth dip at **every** ordinary step through `T`. Thus any proof using that dip must allow the waiting time to depend on the start. A separate family, `240 · 136^L − 7`, has at least `L` rising first returns and nevertheless has a smaller checkpoint ancestor. Backward comparison can settle such a case immediately. The universal case remains open. [Rising returns and the finite-horizon obstruction](../CollatzMarks/MarkLimits.lean)

## Verification

Run `python3 scripts/verify.py` from the checkout. Add `--upstream /path/to/formal-conjectures` to compare the nine-step family, the 19-step family and the conditional proof by residue against the pinned benchmark. The [public audit](../CollatzMarks/Audit.lean) checks 104 named declarations for transitive axioms. The [benchmark client](../checks/AgainstUpstream.lean) also checks that the proof requiring all the residue exclusions cannot be used as an unconditional argument.

On 11 December 2026 the separate Lean4Lean checker replayed 584 project declarations from compiled imports. Starting with an empty environment, it checked **254,380 declarations**, including imported dependencies, through `CollatzMarks.Audit`. Both runs used Lean 4.33.1. The counts overlap. [Checker revision and replay commands](RETURN-PATHS.md#verification)
