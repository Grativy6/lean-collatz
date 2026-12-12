# A switch off the forward path

Every member of the progression n = 262,144q + 19,455 meets a smaller positive start, with q any natural number. The [receiving client](../checks/RelayClient.lean) checks both choices. The [obstruction](../CollatzMarks/Mixed/Obstruction.lean) shows that for every fixed pair of deadlines there are members where no smaller positive start meets in time. They can even be chosen from the orbit component of 1.

## Why walk backwards?

Let T be the ordinary Collatz step. The following formulas hold for every q.

| Quantity | Value |
| --- | ---: |
| n | 262,144q + 19,455 |
| y | 531,441q + 39,443 |
| x | 354,294q + 26,295 |
| p | 221,184q + 16,415 |

At time 30, n reaches y. The odd predecessor x takes two ordinary steps to reach the same y. Instead of working only at y, we use **x**, which is below 2n. The smaller start p reaches 3x + 2 in 21 ordinary steps. These are the two links needed for the [switch](MIXED-CELLS.md).

Write x + 1 = 2ʳu with u odd. Here r is at least one. [The clock proof](../CollatzMarks/Mixed/Handoff.lean) certifies the following schedules.

| 3ʳu modulo 4 | Smaller start | Time from n | Time from smaller start |
| ---: | ---: | ---: | ---: |
| 1 | ⌊x/2⌋ | 2r + 29 | 2r |
| 3 | p | 2r + 30 | 2r + 22 |

For q = 0, the paths from 19,455 and 13,147 meet at 44,374 after 35 and 6 steps. For q = 3, the paths from 805,887 and 679,967 meet at 2,450,650 after 32 and 24.

## Joining observations

Suppose clocks (i,j) establish a meeting of A with B, and (u,v) establish a meeting of B with C. Line up the two observations of B at max(j,u). This gives the A and C clocks

```text
(i + max(0, u − j), v + max(0, j − u)).
```

[Stitch.lean](../CollatzMarks/Mixed/Stitch.lean) proves associativity and shows that every other extension of these receipts adds the same delay to both clocks. That is the earliest schedule **obtainable by advancing those observations**. Earlier meetings could have occurred. In both rows of the table the alignment saves two steps per path over adding the clocks.

## A small language for the search

[Relay.lean](../CollatzMarks/Mixed/Relay.lean) checks words on entire arithmetic progressions. Every letter either preserves a meeting or gives a smaller partner. Its accepted letters are as follows.

| Letter | Meaning |
| --- | --- |
| U | Take the shortcut when the line has fixed parity. |
| E | Walk back to the even predecessor. |
| O | Walk back to the odd shortcut predecessor when the whole line is 2 modulo 3. |
| T | Use the original switch where x is at least 2 and below 2n. Continue at 3x + 2 if the half did not finish. |
| J | At 3p+1 with 0 < p < n, either meet p immediately or continue at 3(3p+1)+1. |

For the progression above the word takes 18 shortcuts, walks back by O, applies T and then follows inverse edges to p. [The client](../checks/RelayClient.lean) also rejects the damaged route that substitutes E for the first O.

The [57 proposed words](../scripts/relay_words.txt) are search hints. [The generator](../scripts/relay.py) tests them on the binary rows and refines the ternary residue when needed. The Lean checker revalidates their congruences, transitions, slopes and terminal comparisons. The [numerical kernel client](../checks/MixedCensus.lean) uses these alongside the earlier affine rules in the full address reduction. The [original theorem](THREE-TARGETS.md) handles U, E, O and T. [The extended theorem](WHICH-DIGIT.md) allows J as well. In either version one conditional move suffices.

The revised upper bound is **5,082,927** labels per period of 1,146,617,856. These are necessary conditions on the first failed adjacent pair, not examples of failures.

After building the project, run `lake env lean checks/RelayClient.lean`. The large census in `checks/MixedCensus.lean` runs separately and took about 21 GiB of peak resident memory on Dust.
