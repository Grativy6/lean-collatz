# Why fifteen steps apart?

A smaller five-modulo-twelve checkpoint can meet the original path
on a different clock. On address 852,989 one particular partner
kept taking **15 more ordinary steps**. The equations explain both
that delay and why it repeatedly costs six more odd updates.

## Where to start

Write the even-index half of the address as
`n = 852989 + 8957952t`. The [earlier calculation](PARITY-TWINS.md)
left a possible visitor at the small projected checkpoint 9,257.
Its lift is `p = 599081 + 6291456t`. Every such p is a checkpoint
smaller than n. A meeting still needs proof.

Take an ordinary clock of i steps on n, with a odd updates. Its
slope on inputs with the same decisions is 3^a / 2^(i−a).
Suppose p takes j steps with b odd updates. For the same meeting
to hold across an arithmetic progression of indices the slopes
must agree.

    8957952 · 3^a / 2^(i−a) = 6291456 · 3^b / 2^(j−b)

The ratio of the two input strides is 3^6 / 2^9. Comparing powers
of three forces **b = a + 6**. Comparing powers of two forces
**nine more halvings**, hence **j = i + 15**. Conversely, at those
costs a meeting at one index extends to every sufficiently aligned
lift. [Ordinary slopes](../CollatzMarks/ClockGap/Scale.lean) ·
[Exact criterion](../CollatzMarks/ClockGap/Stable.lean)

## How long before anyone gets in?

At step 20 the original is at x = 1366328 + 14348907t, having spent
eight odd updates. The selected classes have r consecutive odd and
halving pairs from x, followed by a block of halvings. The top is
at step 20 + 2r. The construction selects enough halvings to force
a later drop. An allowance of 6 + k limits how many **extra odd
updates** a smaller checkpoint can use by a meeting. Its ordinary
clock has no deadline.

For r ≥ 3, let the lower and upper numbers of halvings from the
top be

    L = max(4, 2 · floor(max(0, r − 2k − 8) / 6))
    U = 6 · floor((r − 1) / 10) + 5.

On the selected class for r and k, **every** qualifying checkpoint
misses through L. A smaller checkpoint can meet at U with a single
odd update. This gives a growing delay inside the falling part
itself. [Bounds and quantifiers](../CollatzMarks/ClockGap/Summary.lean)

The extension past four halvings comes from two opposing estimates.
For an even number s of halvings after the top, write h and e for
the visitor's odd and even shortcut inputs. The
[size estimate](../CollatzMarks/ClockGap/Size.lean) gives
e ≤ s + k + 7 when the rise is long enough.
Matching the final s shortcuts to the drop leaves an integer offset c.
At c = 1 the only possible origins are the two already protected by
the [earlier proof](../CollatzMarks/Side/Entry.lean) and its
[side entrance](../CollatzMarks/Side/Fall.lean).
At c ≥ 2 the [reverse cost](../CollatzMarks/ClockGap/Reverse.lean)
forces min(h,r) + 7 ≤ 2e + s. The two inequalities contradict each
other for h ≥ r and r ≥ 3s + 2k + 8. If h ≤ r a stronger version
of the size bound gives r + 2e < h + 2s.
[Comparison](../CollatzMarks/ClockGap/Conflict.lean) ·
[Two exceptional origins](../CollatzMarks/ClockGap/Collapse.lean) ·
[Ordinary clock conclusion](../CollatzMarks/ClockGap/Delay.lean)

The reverse calculation uses a simple [price](../CollatzMarks/ClockGap/Square.lean).
Use c² except that seven costs 50. The opposing odd step from 5 to 7
then doubles the price from 25 to 50, and the step from 7 to 10
doubles it again. Without the correction the first step would fall
one unit short.

## The first twelve halvings

At allowance six this table covers **every** selected rise length
r ≥ 3. The price is the smallest nonnegative allowance at which
the displayed time is available. The first time at a larger
allowance can be earlier.

| Rises | First meeting after the top | Price at that time |
| --- | ---: | ---: |
| 3 through 10 | 5 | 0 |
| 11 | 5 | 6 |
| 12 | 7 | 0 |
| 15, 17 | 7 | 6 |
| 13, 14, 16, 18, 19, 20 | 11 | 0 |
| 26, 27 | 11 | 6 |
| 21 through 25 and every r ≥ 28 | Later than 12 | Open |

For r ≥ 44, L is at least 12. Below that threshold
[affine certificates](../CollatzMarks/ClockGap/Shield.lean)
check the remaining finite list across **all lifts**. The proof
checks earlier times as well as the winning witnesses.
[Exhaustive window](../CollatzMarks/ClockGap/Window.lean) ·
[Minimum prices](../CollatzMarks/ClockGap/Tariff.lean) ·
[Which rows use the 9257 route](../CollatzMarks/ClockGap/Quote.lean)

## How to recognize the visitor

After 37 ordinary ticks p has used 16 odd moves and is at
9(x+1) − 7. To meet at the s-th halving with the two clock
differences, it needs r + s more shortcuts using r − 3 odd
updates, followed by a final unpaired odd move.
The [detector](../CollatzMarks/ClockGap/Detector.lean) starts with

    z = 7 · 3^(r−2) − 2^r.

The starting index has cancelled out. If z is even, halve it. If
z is odd with m odd updates left, subtract 3^m, halve the result
and decrement m. A nonpositive remainder cannot give a new arrival.
The terminal state has m = 0 and z = 1.
[Reduction](../CollatzMarks/ClockGap/Read.lean) ·
[One-pass reader](../CollatzMarks/ClockGap/Locate.lean) ·
[Exactly which clocks persist](../CollatzMarks/ClockGap/Any.lean)

Through 158 rises the scan finds exactly six fresh alignments in
the tested part of the fall. Earlier rows also give the first time
over all smaller checkpoints at allowance six.

| Rises | Halvings | Original steps | Visitor steps |
| ---: | ---: | ---: | ---: |
| 11 | 5 | 47 | 62 |
| 15 | 7 | 57 | 72 |
| 17 | 7 | 61 | 76 |
| 26 | 11 | 83 | 98 |
| 27 | 11 | 85 | 100 |
| 158 | 79 | 415 | 430 |

At 158 the original has used 166 odd updates and the visitor 172.
[Lean proves](../CollatzMarks/ClockGap/Six.lean) that the only
meeting of the two paths inside the 415 by 430 rectangle is its far
corner. Even without a visitor time limit, its first meeting is at
415 for allowances 6 through 239. The [return argument](../CollatzMarks/ClockGap/Loop.lean)
uses the long halving block still ahead. Coming back to the meeting
value would require more odd updates than the budget permits.
The original proof put the first time with **any** smaller checkpoint
at allowance six between 387 and 415 inclusive. The [later
exclusion and uniqueness proof](FIRST-415.md) closes that gap.
The first time is **415** and the only possible visitor arrives at 430.

## How much of the start matters?

The selected 158-rise progression at allowance six fixes 478 low
bits of t. Its 415/430 meeting requires only **238**. Given the
first 237 low bits of that class, the next bit decides whether
this clock alignment begins at 415. All 240 higher bits previously
specified can vary freely. This shorter proof gives a smaller partner
on a much wider progression. The new minimum and uniqueness result at allowance six
also applies across the 238-bit class.
[Last bit](../CollatzMarks/ClockGap/LastBit.lean) ·
[External client](../checks/ClockGapClient.lean)

The [six shorter routes](../CollatzMarks/ClockGap/Wide.lean)
and the old odd-index route remove about **0.002134%** of the
previous surviving cells at depth 352. Most of that change comes
from the odd side. Only children that still passed each price count.
[Entry records](../CollatzMarks/ClockGap/Tickets.lean) ·
[Exact deduction](../CollatzMarks/ClockGap/Net.lean) ·
[Independent count](../scripts/shorter_clocks.py)

## Replay

```sh
python3 -B scripts/side_step.py --rises 158
python3 -B scripts/side_step.py --check
python3 -B scripts/shorter_clocks.py --check
LEAN_NUM_THREADS=1 lake build CollatzMarks.ClockGap.Survivors
lake env lean -DwarningAsError=true checks/ClockGapClient.lean
```

The seven Block modules contain the largest inverse checks. Running
them one at a time keeps peak memory down. The interval tests are
compiled once per source revision.

## Unresolved

[Every remaining parent](../CollatzMarks/ClockGap/Survivors.lean)
still has a surviving refinement at every finite depth. That leaves
44,070 original addresses. The [combined criterion](../CollatzMarks/ClockGap/Cut.lean)
requires every **fixed natural index** eventually to leave the grid.
The selected classes have a prescribed future halving block. The
unrestricted problem cannot assume that block.
