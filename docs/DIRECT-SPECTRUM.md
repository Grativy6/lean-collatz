# What a direct visit can remove

A checkpoint is a positive integer congruent to 5 modulo 12.
Keep the target n at time zero. Can a smaller checkpoint p reach
n using at most twelve odd updates, with no limit on halvings?

The [31-step visitor](TWELVE.md) answers that question in one
family. Here the question is asked on **every** one of the
44,070 surviving parent addresses. Each has 729 possible readings
of the next six ternary digits.

| Count | Result |
| --- | ---: |
| Refined classes before the direct test | 32,127,030 |
| Classes with at least one qualifying visitor | 786,567 |
| Classes left for other arguments | 31,340,463 |
| Parents with both positive and negative readings | 21,659 |
| Parents with only negative readings | 22,411 |
| Whole parents removed by this test | 0 |

Each class describes infinitely many numbers. Each positive class
rules out a least failing checkpoint. A target with two visitors
is charged once. For example, **125 reaches 137 in 18 ticks with
seven odd updates** and **41 reaches it in 19 ticks with eight**.

## Why 137 stands out

The column here is the target modulo 2187. All 83 surviving parents
in column 137 have **591** positive and **138** negative readings.
No other surviving column reaches that many positives. Column 59
contains the earlier 31-step family. It has one positive reading in
each of 75 parents. Every checkpoint with that column has a direct
visitor within twelve odd moves exactly when it leaves 487760
modulo 1594323. The only possible clocks there are 12 odd moves
and 31 ordinary ticks.

The [count](../CollatzMarks/Across/Grid.lean) uses the live grid,
after the earlier [four whole addresses](WHOLE-ADDRESSES.md) have
already left. Some columns pass the coarse ternary filter and
have all 729 positive readings. They have no live parent left.
Counting them again would inflate the improvement.

## A three-way test

These three targets all leave **61373 modulo 531441**.

| Target | Visitor | Minimum odd moves | Minimum ordinary ticks |
| ---: | ---: | ---: | ---: |
| 61,373 | 40,361 | 13 | 33 |
| 2,187,137 | 958,973 | 14 | 35 |
| 4,312,901 | 4,254,845 | 12 | 31 |

[Both minima](../CollatzMarks/Across/Race.lean) are attained by
the visitor shown. One proof bounds the number of odd updates
with no limit on ordinary time. The other excludes every earlier
arrival without assuming an odd budget. The target stride is
57,395,628. The visitor strides are respectively 37,748,736,
25,165,824 and 56,623,104.

[Choose any finite number of parity readings](../CollatzMarks/Across/Three.lean)
and any lower bound on size. For any checkpoint in column 137
there is a lift in each of the three lines above that exceeds the
bound and agrees with that checkpoint on the original address and
all those forward parities. The thirteenth trit separates the
three lines. On their entire common twelve-trit class that digit
also decides whether twelve odd steps suffice. The exact prices
13 and 14 use the additional conditions of the displayed lines.

## From a word to a finite decision

A shortcut applies an ordinary even halving, or folds the forced
halving into an odd update. Write s for the number of shortcuts
and h for the number of odd inputs. The ordinary clock is s+h.

1. For a visit from a smaller checkpoint with h ≤ 12 the
   [strict inequality](../CollatzMarks/Across/Slope.lean)
   2^s < 3^h holds. The proof uses a separate small-target check
   below 464. This step makes the cost and clock transferable in
   both directions, including small representatives.
2. The [transfer](../CollatzMarks/Across/Lift.lean) preserves the
   word of halving counts. Targets with the same remainder modulo
   3^(h+1) agree on the existence of each such clock pair. At
   budget twelve a modulus decides every target precisely when it
   is divisible by 3^13. The [necessity proof](../CollatzMarks/Across/Column.lean)
   uses the direct visitor at index 706.
3. For n = 5+12q the [inverse tree](../CollatzMarks/Across/Tree.lean)
   starts from 5+12q. Its current value has the form y+12·2^s·u.
   Doubling keeps u. An odd predecessor consumes the lowest
   digit of u in base three. The tree unions the results on
   shared digits. [Soundness](../CollatzMarks/Across/Sound.lean)
   proves both directions. Twenty layers suffice since s ≤ 19.
4. The low six digits of q are determined by n modulo 2187.
   The next six give 729 refinements. The [packed table](../CollatzMarks/Across/Table.lean)
   has one ten-bit count per prefix. Its integer is kernel-checked
   against the tree. [Extraction](../CollatzMarks/Across/Slots.lean)
   and the [live row totals](../CollatzMarks/Across/Totals.lean)
   connect it to the count above.

[Every cell](../CollatzMarks/Across/Labels.lean) has exactly one
representative below 3,265,173,504, the product of 4,478,976 and 729.
The same split also holds **inside every finite binary refinement**
of each live address. Multiplication by a power of two permutes the
729 remaining ternary readings. Consequently the count of positive
extensions is unchanged even if the binary prefix came from a much
longer prior search.

## Replay

```sh
python3 -B scripts/direct_spectrum.py --column 137
python3 -B scripts/direct_spectrum.py --target 137
python3 -B scripts/direct_spectrum.py --target 61373
python3 -B scripts/direct_spectrum.py --check
LEAN_NUM_THREADS=1 lake build CollatzMarks.Across.Three
lake env lean -DwarningAsError=true checks/DirectSpectrum.lean
```

The Python control goes forward from parity representatives.
It keeps the cheapest qualifying word and checks all 729 packed
column counts. The [external client](../checks/DirectSpectrum.lean)
checks the counts, exact residual question and worked examples.

## Unresolved

At every finite binary depth, every live parent still has a
surviving extension after the direct filter and the earlier clock
cuts. The [remaining obligation](../CollatzMarks/Across/Exit.lean)
is to show that **each fixed natural index** eventually exits.
The surviving extension may change with depth. The count alone
settles neither that obligation nor unrestricted Collatz.
