# The ninth move buys the meeting. The tenth can buy another visitor.

Two ordinary Collatz paths have independent clocks. We watch a start
n through step H. A visitor is a positive p below n that reaches an
observed value, possibly at a different time. Its allowance d counts
extra odd moves relative to n at that contact. There is no independent
time limit on p.

One rung means an odd step followed by the mandatory halving.
Take a first climb of r ≥ 2 rungs, one further halving, and a second
climb of s ≥ 1 rungs. Both lengths are exact. The second peak Y is at
step H−1, where H = 2r + 2s + 2. We then watch one more halving to Y/2.
The [setup](HALVING.md) explains these choices.

## A pair to try

| Start | Remainder mod 19,683 | Remainder mod 59,049 | Visitors by step 20 at allowance ten |
| ---: | ---: | ---: | --- |
| 122,952,319 | 12,301 | 12,301 | 102,344,703 at step 43 |
| 42,330,751 | 12,301 | 51,667 | 35,235,839 at step 43 and 23,490,559 at step 45 |

Both have r = 7 and s = 2, the same twelve low binary digits, and
peaks divisible by four. Neither has an earlier visitor even at
allowance ten. At allowance nine, each has exactly one visitor.
At ten, **23,490,559 → 70,471,678 → 35,235,839** explains the second
arrival in the second example. [The client](../checks/SpareClient.lean)
checks the two paths and excludes every other eligible pair of clocks
and sources at the last observation.

## All new arrivals in the long cases

Assume r ≥ 4 and r+s ≥ 7. Suppose the earlier window through H−1
did not admit a visitor at the current allowance d ≤ 10.
A visitor appears at H precisely when d ≥ 9, Y is divisible by four,
and the following row applies.

| r | s | n modulo 19,683 |
| ---: | :--- | :--- |
| 4 | at least 3 | 10,456 |
| 5 | at least 2 | 14,454 or 16,530 or 19,221 |
| 5 | at least 3 | 12,301 |
| 7 | at least 2 | 12,301 |

On these rows, no earlier visitor exists even at allowance ten.
With the double exit the exact minimum allowance is nine. This
applies at every size. For example, 8,948,383 meets 7,448,575
in 18 and 41 steps. See [exact change and price](../CollatzMarks/Spare/Bill.lean)
and [the rows](../CollatzMarks/Spare/Change.lean).

Let P = floor(16,384 · (n+1) / 19,683) − 1.
At nine the only pair is **P at H+23**.
At ten the only possible additional pair is **(2P−1)/3 at H+25**.
It exists exactly when P modulo 3 is 2, equivalently n modulo 59,049
is one of 34,137, 36,213, 49,822, 51,667 or 58,587.
These are exact integer formulas. The conclusion is about the indicated
new arrivals. It places no restriction on visits after H.
[First visitor](../CollatzMarks/Spare/Unique.lean) ·
[Both clocks](../CollatzMarks/Spare/Additional.lean).

## Why a finite test suffices here

1. A missed earlier window leaves a spare route through the parallel
   base. [Separate the last two parts](../CollatzMarks/Spare/Factor.lean)
   of the incoming path. Moving the cut back one halving makes both
   signs of the correction reversible. Every odd update of the
   negative path ending above two grows the magnitude by at least 8/3.
2. [Growth and the price](../CollatzMarks/Spare/Bounds.lean) bound
   both rung indices and the binary width at every fixed allowance.
   [Eight shapes](../CollatzMarks/Spare/Table.lean) survive through
   ten. [Six targets](../CollatzMarks/Spare/Doors.lean) suffice to
   read them. The shared [row checker](../CollatzMarks/Second/Receipts.lean)
   is applied at n−1 for negative offsets.
3. [Compare with earlier arrivals](../CollatzMarks/Spare/New.lean).
   Several real paths add no new answer. The five surviving remainders
   have a common [rounding formula](../CollatzMarks/Spare/Quotient.lean).
   [Track both clocks](../CollatzMarks/Spare/Time.lean), exclude a
   return costing one extra odd move, and the only new source at ten
   must start one odd shortcut before P.
4. The full [decision rule](../CollatzMarks/Spare/Decision.lean) also
   covers short climbs. It uses a 16-step reverse test for the earlier
   contact, both lengths, the final d ternary digits and, sometimes,
   the peak flag. [The small-start check](../CollatzMarks/Spare/Short.lean)
   requires every forward scan to exceed its allowance. The
   [large-start estimate](../CollatzMarks/Spare/Slope.lean) covers the
   rest. The 16 steps bound the auxiliary calculation.

## What a receipt loses

For every fixed d and n > 6^d, the last d ternary digits, the two
lengths and the peak flag suffice for this question. The low 4d+12
binary digits can replace the two lengths. For every d there are
starts arbitrarily far out where even the exact lengths and any
fixed modulus together with the ternary digits lose the answer
without that flag. [Sufficiency](../CollatzMarks/Spare/Keep.lean) ·
[Sharp condition](../CollatzMarks/Spare/Twin.lean).

Among the new arrivals, keep the lengths, peak flag and any finite
number of low binary digits. The tenth trit can still change the
headcount. [The opposite answer](../CollatzMarks/Spare/Trit.lean)
occurs above every floor in every positive orbit component.

For the long cases, n modulo 3^d equal to zero or one excludes a
meeting here at **any** fixed d. Convergence of all the misses in
just the zero class above any floor would imply ordinary Collatz.
[Remaining problem](../CollatzMarks/Spare/Silent.lean).
