# A visitor at step 95, a drop at 96

For natural numbers d and q let

    n = 27 + 2^59 · 3^d · q.

Use the ordinary map F. A smaller visitor is a positive p < n with F^j(p) = F^i(n). The allowance is the number of extra odd operations permitted on the visitor by the time it meets n. There is no cap on j or on the number of halvings.

## The result

Every n on this family stays at or above itself through time 95. At 96 it drops to 3^(d+37)q + 23. At time 95 the smaller start

    p = 2 · 3^(d+36) · q + 15

gets to the same value in one step. [Three ordinary readings](../CollatzMarks/Second/NinetyFive.lean).

With an allowance of d the first qualifying contact is exactly step 95. **For each fixed natural bonus C, this remains true at d+C for all sufficiently large d, uniformly in q.** In fact at most ⌊15 · 3^C / 2^C⌋ depths admit even one exceptional q. This bounds the number of exceptional depths. It leaves their maximum unspecified. [Proof](../CollatzMarks/Second/Limit.lean).

For q = 1 the integer part of log base 3 of n is d+37. Thus a logarithmic allowance plus any fixed bonus eventually gives the same deadline. Even allowing another ⌊log₂ ⌊log₃ n⌋⌋, fewer than one in 40,000 depths in every block [2^m, 2^(m+1)) with m ≥ 100 admit an earlier visit. This is a count of depths along the stated family. [Explicit bound](../CollatzMarks/Second/Bands.lean).

## Why the small number 92 matters

The path of 27 is at 92 after 94 ordinary moves, 37 of them odd. No smaller positive path visits 92. A visit from 27 itself is unique because the path subsequently reaches the ordinary cycle.

The lifted time-94 target is 4 · 3^(d+37) · q + 92. Advance any proposed earlier contact there. A visitor using at most d+37 odd operations cannot be smaller. In the remaining case subtract the high part from the final d+37 odd operations. The resulting odd seed w reaches 92 with exactly d+37 odd moves. The allowance left on the prefix forces

    2^C · (w+1) < 30 · 3^C.

Every seed can visit 92 only once. Therefore a fixed C permits only finitely many exceptional depths. [Extracting the seed](../CollatzMarks/Second/Earlier.lean).

A seed is only one part of a positive receipt. If it reaches 92 after t shortcuts, a true visitor must reach 4 · 2^t · q + w with at most C odd operations and still start below n. [The two-way test](../CollatzMarks/Second/Sieve.lean) proves that this is also sufficient.

## A checked exception and the external search

At C = 37, d = 237 and q = 576,359,392,501,035,856, the seed 36,791,535 gives an actual smaller path. It arrives at time 801 on its own clock and uses 311 odd moves against 37 on the original. [Lean checks this contact](../CollatzMarks/Second/Control.lean). The same module gives explicit conditional theorems for a finite seed census. Their screen hypotheses are visible. The eventual result and its cardinality bound do not require that census.

## Unresolved

This family already has descent at time 96. It tests how long a cheaper proof must search, while the unrestricted conjecture still requires a smaller visitor or a visit to 1 for every start above 1.
