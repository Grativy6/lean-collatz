# One more halving

Start two ordinary Collatz paths independently. The first starts at n.
A visitor can start at **any positive p below n**. The two paths can
meet at different times. At the meeting the visitor may have spent up
to nine more odd moves than the first path. There is no tick limit on
the visitor.

| Start | Peak at tick 19 | Meeting by tick 19 | Meeting by tick 20 |
| ---: | ---: | :---: | :---: |
| 163,263,103 | 3,138,191,090 | No | No |
| 203,573,887 | 3,913,032,068 | No | Yes |

Both starts read 12,301 modulo 19,683 and 639 modulo 2,048. Both
have climb lengths 7 and 2. The difference is visible in the peaks.
Only the second is divisible by four. Its next halving reaches
**1,956,516,034**. Starting at **169,453,567** reaches that same
number in 43 ticks. The odd counts are 9 and 18.
[Check the examples](../checks/HalvingClient.lean).

## What the bit decides

For a general first length r ≥ 2 write n + 1 = 2^r u with u odd.
Each odd move followed by its mandatory halving counts as one rung.
The first climb ends at 3^r u − 1. We take the case where this is
2 modulo 4, then halve once to get x. Write x + 1 = 2^s v with v odd.
The second climb ends at Y = 3^s v − 1 at ordinary tick 2r + 1 + 2s.

[Aligned](../CollatzMarks/Halving/Aligned.lean) fixes r = 7, s ≥ 2,
n ≥ 2^13 · 3^9 and n ≡ 12301 modulo 3^9. Every such n has no qualifying
visitor through that second climb. At the very next halving the answer
is yes **if and only if 4 divides Y**.

At each fixed s the remainder of n modulo M decides the question
on this family exactly when 2^(s+10) divides M. This holds above
any further starting floor. The extra bit is bit s+9 counting from
zero when reading n from the low end. An observer who has already
computed Y can send just the divisibility flag. No fixed positive
modulus works across all second lengths, even with s given separately.
[Translation by one period](../CollatzMarks/Halving/Shift.lean) ·
[Sharp bound](../CollatzMarks/Halving/Price.lean).

## How the visitor gets in

* [The extra edge](../CollatzMarks/Halving/Split.lean). If Y is 2
  modulo 4, Y/2 is odd. The only incoming move is the halving from Y.
  A direct drop counts too. If 4 divides Y, the odd predecessor
  (Y/2 − 1)/3 also exists. Small r or r+s can give a cheaper starting
  point immediately.
* [Parallel climb](../CollatzMarks/Halving/Branch.lean). For r ≥ 4
  the base w = (3^r u − 3)/4 is at least n and divisible by three.
  A visitor cannot enter at w. It has to reach a spare incoming edge
  at a rung i with 1 ≤ i < s. This is an exact reduction with the
  same bound p < n.
* [Cycle](../CollatzMarks/Halving/Cycle.lean). For r = 2h+1 use
  the ordinary negative cycle −5 → −14 → −7 → −20 → −10 → −5.
  After 5h+2 steps it is at −7. Matching its parity choices from
  the positive start V = 2^(h+2)(n+1) − 5 takes us to 16w+5.
  Four further moves give 6w+2, four times the first rung on w.
* [Launch](../CollatzMarks/Halving/Launch.lean). If 3^d divides
  V+1 and 2^d · 2^(h+2) < 3^d, take p = 2^d ((V+1)/3^d) − 1.
  This p is positive and below n and reaches V in 2d ordinary steps.
  With 4 dividing Y it reaches Y/2 at tick 2d + 5h + 6 + 2s
  and spends exactly d extra odd moves.
  [Both clocks](../CollatzMarks/Halving/Clocks.lean) specialize to
  16+2s and 39+2s at h = 3 and d = 9.

## How far the conclusion reaches

[Both outcomes](../CollatzMarks/Halving/Components.lean) occur
arbitrarily high in every positive orbit component. The starts can
agree on the low s+9 bits and on any prescribed number of low ternary
digits. In particular both answers occur among numbers reaching 1.
The meeting is a way to transfer convergence from a smaller start.
The unrestricted conjecture remains equivalent to convergence on the
misses in this one family, even fixing s and removing a finite prefix.
