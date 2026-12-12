# Meeting the integer quarter

**Fix any positive odd u.** Among every 128 consecutive choices of the nonnegative integer d, at least one start

    n = 2^(d+2) · u − 1

meets its own positive integer quarter p = ⌊n/4⌋. The two clocks differ by exactly two ordinary steps. This statement covers unbounded d. It allows gaps between the successful exponents and leaves general Collatz convergence open.

[Window theorem](../CollatzMarks/Mixed/Recurring.lean) · [Four tests](../CollatzMarks/Mixed/Quarter.lean) · [Quick client](../checks/QuarterClient.lean)

## The two paths

For n = 4p+3 as above, set v = 3^d · u. Write F for the ordinary Collatz map. Applying an odd step and its immediate halving multiplies the shifted value x+1 by 3/2. That gives two exact readings.

| Start | Ordinary steps | Reading |
| --- | ---: | --- |
| n | 2d + 4 | 9v − 1 |
| p | 2d | v − 1 |

It suffices that v modulo 512 is 79, 147, 211 or 403. Take nine shortcuts on each reading. A shortcut halves an even number and performs an odd update with its following halving in one tick. The larger reading uses two fewer odd updates. Both sides end at the same value, including the contribution of every higher digit of v.

The new ordinary clocks are either (2d + 15, 2d + 13) or (2d + 16, 2d + 14). In the first case, advancing both by one more step makes the second schedule usable too. These are sufficient times.

Multiplication by three preserves odd residues. The finite check starts from each odd residue modulo 512 and finds a hit within 128 positions, counting the starting position. The same argument works after any starting exponent. At u = 237 and initial d = 0, these four tests first hit at d = 127. The sharp wait is about this set of tests. Other ways of proving a meeting may work earlier.

## An example above the verified interval

With u = 2213 and d = 9 the reading is 79 modulo 512. The paths meet at 20673263.

| Start | Ordinary steps |
| ---: | ---: |
| 4532223 | 34 |
| 1133055 | 32 |

The quarter is below the already [verified floor](../CollatzMarks/IntervalCertificate.lean) of 4478976. The client therefore proves that **4532223 reaches 1**. It does not extend the consecutively verified interval up to that number.

## What this adds to the grid

The [first child table](CHILD-GRID.md) left both children open at row 75775 and ternary label 759. The example belongs to the high child 337919 modulo 524288.

For any q, take k = 524288q + 337919. Two ordinary steps reach the [earlier start](WHICH-DIGIT.md) at parameter 3q + 1. Each of its two possible smaller senders has an odd predecessor too. Their predecessors are 354294q + 228353 and 442368q + 285119. Pulling the meeting back along the two edges gives a smaller partner for k whichever alternative applies. For even q the quarter test also works.

[Return](../CollatzMarks/Mixed/Return.lean) proves both that the five-letter language has no single word on this line and that every member has a smaller partner. This removes all 1,110 listed trit labels at that binary residue.

[Five further labels](../CollatzMarks/Mixed/Twin.lean) have certificates on both children of the next binary split. They are 684, 1230 and 1846 at 372735, plus 478 and 1230 at 375807. [Refit](../CollatzMarks/Mixed/Refit.lean) intersects the new filter with the previous one and recomputes the bound without charging a removal twice.

[QuarterCensus](../checks/QuarterCensus.lean) gives the new upper bound **9,346,063** per period of **2,293,235,712** for the first failed adjacent pair. The period is unchanged from the child table. A surviving address does not exhibit a failure.

## Replay

With the pinned project dependencies in place, run `python3 -B scripts/replay_children.py --example` for the two worked contacts. Use `python3 -B scripts/replay_children.py` for the numerical reduction including the final adjustment. The heaviest stage is the parent-list check. It needs about 15.3 GiB of resident memory.
