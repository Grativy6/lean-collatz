# Why the clock proof starts adding cases at 25

A second proof can settle a case that the first proof already
settled. How much does it add? For the height-12 family on address
236,201 there is an exact answer.

| Repeats k | First failure of the residue test, in shortcuts | Does the clock proof add a new cell at entry? |
| ---: | --- | --- |
| 4 | 33 | No |
| 5 through 24 | 3k + 22 | No |
| 25 and above | All scores pass through 3k + 23 | Yes |

Here entry means the first depth at which the defining congruence
is fully specified, **d = 3k + 12** extra binary digits. A later
score may catch some of the descendants. The count below accounts
for that overlap.

## One example

Use n = 236201 + 4478976t. Take k = 25 and t = 86175813079561938674288484.
The [checked client](../checks/HorizonClient.lean) gives

| Start | Ordinary steps |
| ---: | ---: |
| 385979398563844013835609937148585 | 159 |
| 221108566676619862099361789 | 115 |

Both reach 929335095667032069459748299153790. The second start
is smaller and reads 5 modulo 12. The first passes every score
from shortcut 11 through shortcut 98. Its entire index class modulo
2^87 has a smaller checkpoint partner by the [height-12 proof](../CollatzMarks/Climbs/Twelve.lean).

## Why exactly 25?

The [clock condition](../CollatzMarks/Climbs/Home.lean) selects
one index class for each k. After ten shortcuts the path has used
nine odd updates and reached 4540211 + 86093442t. Adding five to
this value gives 2^(3k)u with u odd. This exact power of two makes
the families for different k [disjoint](../CollatzMarks/LocalFloor/Tags.lean).

Three shortcuts take 8v − 5 to 9v − 5, using two odd updates.
For the [score test](WHOLE-ADDRESSES.md) each such block adds

    2 · 485 − 3 · 306 = 52

units of slack. The first ten shortcuts supply 2350 units before
the residue adjustment. The [block proof](../CollatzMarks/LocalFloor/Blocks.lean)
also covers intermediate steps. After k repeats the value is
3^(2k)u − 5. The clock condition fixes it to 5912 modulo 8192
and divisibility fixes it to 22 modulo 27. Their joint representative
is 63256 modulo 221184.

This leaves the same [thirteen-step tail](../CollatzMarks/LocalFloor/Tail.lean)
for every k, as far as the odd count and the low three trits are
concerned. Over what the initial 2350 units buy, the first ten
steps of the tail cost at most 208. The eleventh costs 225.
The twelfth and thirteenth both cost 1270.

    52 · 24 = 1248 < 1270 ≤ 1300 = 52 · 25

The [threshold theorem](../CollatzMarks/LocalFloor/Threshold.lean)
covers all k ≥ 4. The dividing line comes from the fixed tail.

## What remains on the grid?

At depth 352 the [count](../CollatzMarks/LocalFloor/Net.lean)
removes the intersection with the [residue-aware survivors](WHOLE-ADDRESSES.md).
Each new prefix enters in state 20 with score 12 + 2k. Earlier
prefixes split and pay the next price like every other cell.
The [Python control](../scripts/clock_intersection.py) instead
counts backwards from the final layer. It checks that each k from
25 through 113 contributes a positive number of descendants.

```text
27275255987189237475816995865092035032683234796479921550041905560964636150994587349023606708594421344066  before
61937146636358761355861558500776775727261299937383019664536476396786354763  additional removals
27275255987189237475816995865030097886046876035124059991541128785237374851057204329359070232197634989303  after
```

The additional removal is about 2.27 × 10⁻³⁰ of the preceding
count. The exact separation between the two tests is more informative
than the size of this correction.

```sh
python3 -B scripts/clock_intersection.py --check
python3 -B scripts/clock_intersection.py --bits 90
lake build CollatzMarks.LocalFloor.Exit
lake env lean -DwarningAsError=true checks/HorizonClient.lean
```

[The next investigation](PARITY-TWINS.md) studies 852989. It tests whether any finite forward parity record fixes the first time a smaller checkpoint can enter.

## Unresolved

All 44,070 addresses still have a surviving refinement at every
finite depth. The [combined target](../CollatzMarks/LocalFloor/Exit.lean)
asks whether every fixed natural index eventually exits. This
quantifier remains open.
