# An earlier low score still counts

[Four whole addresses and the next trit](WHOLE-ADDRESSES.md) takes this comparison further. The clock correction below is included in the newer test at shortcut 43.

The [original count](THINNING.md) tested a single horizon on the
44,074 possible addresses for a least failing checkpoint. Keep
the same 352 additional binary digits per address. There are
2^352 refined cells per parent. At this resolution one cell
represents an entire arithmetic progression.

| Test | Remaining in units of one parent | Percentage of the previous row |
| --- | ---: | ---: |
| Original score of at least 225 at shortcut 363 | 0.26849 | — |
| Sharper minimum of 227 at shortcut 363 | 0.09799135 | 36.4972% |
| Sharper minimum at every shortcut from 11 through 363 | 0.01214251 | 12.3914% |

The prefix test keeps **4.522512%** of the earlier single-horizon
survivors. These are counts of residue classes. Every original
parent still has surviving children, and these fractions say
nothing about the probability of convergence.

[Lean comparison of all three counts](../checks/ExactCount.lean)
· [Exact prefix total](../CollatzMarks/SievePath/Total.lean)
· [Independent Python implementation](../scripts/read_prefixes.py)

## Why the final score loses information

In the address 236201 + 4478976t, change a single binary digit of
the index. Count the odd inputs among the shortcuts. A shortcut
halves an even number or applies 3n+1 and then halves the result.

| Index t | Score at 33 | Score at 34 | Score at 35 |
| ---: | ---: | ---: | ---: |
| 1,339,236 | 19 | **19** | 20 |
| 3,436,388 | 20 | 20 | 20 |
| Minimum needed | 19 | **20** | 20 |

Both pass the last test. The first already fell short at 34.
That earlier calculation proves a visit to one or a meeting with
a smaller checkpoint. Later steps cannot erase that witness.

## The stronger inequality

Suppose the original positive start n is prime to three and has
neither a finish nor a smaller checkpoint meeting. Every later
shortcut value x stays prime to three. For odd x congruent to
one modulo three, 4x+1 is a checkpoint. For an odd value congruent
to two use the existing bounded-ancestor lemma. At an even value
use the older bound after one more halving. These three comparisons
give 3(n+1) ≤ 32(x+1).

Every x also stays above 4,478,976 because the verified interval
would supply a finish. Keeping only 2^20 of that lower bound
controls the additive error at each shortcut. After t shortcuts
with a odd inputs the necessary inequality is

    3 · 2097152^t ≤ 32 · 1048577^t · 3^a.

Raising both sides to power 485 and comparing integer powers gives
485a + 1045 ≥ 306t. At t = 11+d this requires at least

    floor((306d+2805)/485)

odd inputs. The proof covers all d. The count below uses d ≤ 352.
[Height argument](../CollatzMarks/SievePath/Floor.lean) ·
[Integer inequalities](../CollatzMarks/SievePath/Barrier.lean)

## Counting without enumerating the grid

On each binary split exactly one child adds an odd update.
The Python control keeps a count per score. The Lean recurrence
packs these counts into the digits of one integer. Its base B
is larger than the entire population in a row, so a carry never
mixes scores. Multiplication by 1+B creates both children.
Dropping the low digits discards the children below the current
minimum. Reduction modulo B−1 recovers the total.
[Arithmetic proof](../CollatzMarks/SievePath/Packed.lean) ·
[Recurrence](../CollatzMarks/SievePath/Count.lean)

## Count an additional meeting only once

The [climb comparison](CLIMBS.md) supplies a smaller checkpoint
for two subfamilies of 236,201. At k = 4 the prefix test already
rejects every lift. At k = 7 an entire group got past the score
test through shortcut 44. Count its surviving extensions at
352 bits before removing it.

| Count | Exact number of refined cells |
| --- | ---: |
| Prefix survivors | 111395287706903076764410211990661102010716169997206483694820507473608372042501531740627484602558444061788 |
| Additional k = 7 exclusions | 57355963397175228242439919355841807595220581237501587678210844933203842790087455398899530 |
| After both tests | 111395287706903019408446814815432859570796814155398888474239269972020693831656598536784694515103045162258 |

Only that k = 7 group is credited beyond the prefix count.
[Exact overlap](../CollatzMarks/SievePath/Overlap.lean) ·
[Every parent retains a child](../CollatzMarks/SievePath/Screen.lean)

## Replay

```sh
python3 -B scripts/read_prefixes.py --check
python3 -B scripts/read_prefixes.py --address 236201 --bits 352
python3 -B scripts/read_climbs.py --check
```

The remaining statement is pointwise. For each fixed natural
index in each eligible address, some finite horizon must reject
that index. [The equivalence](../CollatzMarks/SievePath/Screen.lean)
leaves this open. A sequence of ever smaller counts alone cannot
establish that statement.
