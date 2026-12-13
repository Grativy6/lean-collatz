# The negative-five cycle and the tenth repeat

Consider any positive integer of the form

    n = 8^k u − 5,     k ≥ 1,     u positive and odd.

Use the ordinary Collatz step. A meeting counts when some positive
p below n reaches the same value, on its own clock, with at most d
more odd moves than n has used at that point. Assume n modulo
3^d is 0 or 1. With d = 0 this condition holds for every n.

**No qualifying meeting occurs through step 5k−1.** At the
next three ticks the complete answer is as follows.

| Repeats k | Which u qualify? | First original tick |
| --- | --- | --- |
| 1–9 | Every odd u | 5k |
| 10–11 | u ≡ 1 mod 4 | 5k+2 |
| 12–21 | u ≡ 5 mod 8 | 5k+2 |
| 22 onward | None | Clear through 5k+2 |

The omitted residues in the middle rows also stay clear through
5k+2. An eligible start can use clock zero, which covers a direct
drop. All halvings on a visitor path are allowed. This is uniform
in k, u and the stated allowances.
[Exact rule](../CollatzMarks/MinusFive/Window.lean) ·
[Checked examples](../checks/MinusFiveClient.lean)

## Why nine, eleven and twenty-one?

At step 5k the value is z = 9^k u − 5. The old edge comes
from 2z. A new odd predecessor must be

    v = 3^(2k−1) u − 2,    3v+1 = z.

The ratio (9/8)^k crosses 3 between nine and ten repeats.
Up to nine, v is a smaller start. From ten onward, v exceeds n.
An earlier visitor might still reach v, so a height comparison
alone cannot settle the question. [The second entrance](../CollatzMarks/MinusFive/Gate.lean)
excludes all such visitors within the allowance.

The next tick halves z. If z/2 is odd, the next odd operation
requires the [third shadow estimate](../CollatzMarks/MinusFive/Next.lean).
Otherwise we reach z/4. This is a drop through eleven repeats.
For u ≡ 5 modulo 8, z/4 is even and its odd predecessor
(z/4−1)/3 is a multiple of three. That predecessor fits through
twenty-one repeats. Every path entering a multiple of three
consists solely of halvings up to that point. The two thresholds
come from crossing 4 and 12, with the small additive terms
checked in [the quarter proof](../CollatzMarks/MinusFive/Quarter.lean).

## A scale that respects the whole cycle

The ordinary negative path runs

    −5 → −14 → −7 → −20 → −10 → −5.

The magnitude w of a negative input follows w/2 or 3w−1.
Adding the positive and negative magnitudes cancels the two unit
offsets. The [lifting lemma](../CollatzMarks/Mirror/Shadow.lean)
transfers the calculation back to positive paths.

An ordinary square misses the required factor at 5 → 14,
since 14² = 196 is less than 8 × 5² = 200. Setting E(14) = 200
then forces E(7) ≥ 50 at the next halving. Use E(7) = 50
and leave the other squares unchanged. A halving multiplies E by at least 1/4,
and an odd step multiplies it by at least 8 on paths to 10.
Both bounds are equalities around this cycle. On the separate
route to 4, E(4) = 19 and E(8) = 75 allow the stronger odd
factor 33/4. [Local inequalities](../CollatzMarks/MinusFive/Energy.lean)

A path of j steps with a odd moves reaching shadow b satisfies

    F^a E(w) ≤ 4^j E(b),

with F = 32 or 33 according to the route. This controls all
lengths at once. [The comparison](../CollatzMarks/MinusFive/Balance.lean)
rules out cheap arrivals. For a visitor with extra odd moves, the
last required odd steps force the preceding point to lie in a
[protected interval](../CollatzMarks/MinusFive/Wall.lean).
The low ternary representative matters there.

## Two ticks farther

[Four visitors](FOUR-GUESTS.md) follows the branch 9^k u ≡ 15 modulo 16.
For k ≥ 10 it gives a smaller partner at 5k+4 and identifies
every visitor at the first meeting at allowances zero and one.

On a different branch, [a much smaller start](BRIDGE.md) can
meet the original with the same odd-move count. This uses two
specified clocks without a first-arrival claim.

## How far this takes us

Every positive cell rules out a least failure by using d = 0.
Every row and every odd remainder of u modulo 8 also occurs
at arbitrarily large powers n = 3^d with d extra odd moves.
[Power construction and a check through step 137](../CollatzMarks/MinusFive/Powers.lean)

For each fixed k ≥ 22, d and starting floor, even the subclass
with n divisible by 3^d and clear through 5k+2 intersects every
positive orbit component. Proving convergence there would prove
ordinary Collatz. The reduction is the theorem
[MinusFive.residual](../CollatzMarks/MinusFive/Window.lean).
It leaves that convergence question open.
