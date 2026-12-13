# The seventh target tick

Start at **4,541,441**. The first six positions after the start admit no smaller checkpoint visitor within the stated price. At seven, the start meets 4,480,313 at **7,663,684**. That visitor has taken 38 ordinary steps. A second example starts at **4,876,277**. At seven it meets 4,566,353 at **1,371,454**, after 25 visitor steps.

Both starting numbers in a pair leave remainder 5 modulo 12. The smaller one is the visitor. At the meeting it may have made at most twelve more odd updates than the original. A halving and an odd update each take one tick. Only the target time is minimized.

```sh
python3 -B scripts/seventh_tick.py --target 4541441
python3 -B scripts/seventh_tick.py --check
lake build CollatzMarks.Seventh.Extra
lake env lean -DwarningAsError=true checks/SeventhClient.lean
```

## Which exclusions are new?

Keep the [earlier grid](FIFTH-SIXTH.md) of 44,070 parents. Each has 729 refinements. Of the 30,595,970 that missed through tick six, **7,797** first admit a qualifying visitor at seven. That leaves 30,588,173.

| Branch with a gain | New refinements | Parents affected | Parents with their first hit |
| --- | ---: | ---: | ---: |
| 1 modulo 32 | 2,279 | 449 | 150 |
| 125 modulo 128 | 9 | 9 | 0 |
| 2,037 modulo 2,048 | 5,509 | 145 | 10 |
| **Total** | **7,797** | **603** | **160** |

The [Lean census](../CollatzMarks/Seventh/Census.lean) proves the union, the difference and the 160 first contacts. Counts by branch are from the [forward computation](../scripts/seventh_tick.py). There are now 33,823 parents with at least one hit. Every parent retains a miss. A success excludes a possible least failure. A miss leaves later meetings open.

### Where the paths enter

At an odd target z, a visitor whose last step was odd already passed z. The other possible predecessor is 2(3z+1). It is even and 2 modulo 3, so it cannot be a checkpoint or have an odd predecessor. The [fresh entrance](../CollatzMarks/Seventh/Base.lean) is therefore equivalent to reaching **4(3z+1)**. Undoing two compulsory halvings lets us work above the original start even on the lowest branch.

[Peel the remaining odd steps](../CollatzMarks/Seventh/Stems.lean), [cancel the common scale](../CollatzMarks/Seventh/Scale.lean), then [test the possible offsets](../CollatzMarks/Seventh/Rules.lean). A pair (b,c) sends the existing inverse search to 2ᵇn+c. The powers of two and three leave a strict gap of one part in 75, enough to compare the lifted source with n. Each candidate also has a [return construction](../CollatzMarks/Seventh/Witness.lean).

The [ordinary clock proof](../CollatzMarks/Seventh/Seventh.lean) covers the other branches. At 17 modulo 128 the visitor can start directly at the meeting, but that family has already been excluded from this grid. For example 476,661,749 from the earlier case study does have a visit at seven. The old sieve had already handled its family, so it contributes nothing to the new count.

[Subtracting the earlier tree](../CollatzMarks/Seventh/Delta.lean) lets the kernel reuse the populations through four and [check just the increases](../CollatzMarks/Seventh/Pack.lean). Each live row selects its own tree. Joining paths before counting means multiple visitors cannot earn multiple exclusions for one cell.

## The fourteen at 231,413

For this parent write n = 231,413 + 4,478,976t. [Exactly fourteen](../CollatzMarks/Seventh/Fourteen.lean) residues of t modulo 729 remain at price twelve.

    61  88  223  304  331  361  385  412  466  547  574  628  655  709

All but **361** are 7 modulo 27. Can the one exception be removed?

Write t = s + 729k. The [weighted reader](../CollatzMarks/Seventh/Reader.lean) prunes a branch only when the growth bound or the factor of three forbids a meeting. The visitor's time bound follows from the odd count. [Nine lifts of each index](../CollatzMarks/Seventh/Price.lean) suffice because the [transport proof](../CollatzMarks/Seventh/Lift.lean) extends their answers to every k.

| Index s | Minimum 13 when | Minimum 14 when |
| ---: | --- | --- |
| 223 | k is 2 modulo 3 | k is 0 modulo 9 |
| 331 | Never | k is 4 modulo 9 |
| 361 | k is 0 or 1 modulo 3 | k is 2 modulo 3 |
| 385 | Never | k is 1 modulo 9 |
| 709 | Never | k is 1, 3 or 5 modulo 9 |

All other cases miss through 14. Among the 126 lifted classes, nine need 13, nine need 14, and 108 still miss. Only index 361 clears in full. Every start **1,617,141,749 + 3,265,173,504k** has a qualifying visitor at price 14. The [additional exclusion](../CollatzMarks/Seventh/Extra.lean) leaves **30,588,172** classes on the original grid after applying the higher price to this one parent. This is a separate claim from the uniform price-twelve count.

## Unresolved

A least failing checkpoint in this parent would require **t ≡ 7 modulo 27**. Thirteen of its original refinements still have some lift beyond the price-fourteen test. The [remaining obligation](../CollatzMarks/Seventh/Exit.lean) is to prove that each fixed natural index eventually leaves the surviving set. Every parent still has a survivor at each prescribed finite binary depth. This leaves unrestricted Collatz open.
