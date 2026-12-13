# When the first partner misses

[The earlier comparison](PAIRED-DELAY.md) ended one branch at
an exact meeting and left the other branch open. What happens to
that same partner when the last odd move fails?

Take k ≥ 3 four-and-one blocks. Let x be the original value after
12k ticks. On the branch x ≡ 5 modulo 32, write x = 32q + 5. The
original reaches 6q + 1 after another five ticks. The proposed smaller
partner has already reached 2q. That value is even. It must halve to
q instead of following the odd rule to 6q + 1.

## A hundred ticks separate two answers

For the start **35,122,735** the proposed partner is **23,734,615**.
It eventually joins. It loses the race.

| Question | Smaller start | Original tick | Visitor tick | Meeting value |
| --- | ---: | ---: | ---: | ---: |
| When can any qualifying visitor first join? | 30,448,957 | 71 | 1 | 91,346,872 |
| When does the proposed partner first join? | 23,734,615 | 171 | 62 | 16 |

The first answer holds for every allowance from zero through five
extra odd moves. [The reverse calculation](../CollatzMarks/FiveExit/Exclude.lean)
allows an arbitrary visitor clock. Its fuel limits the branching proof.
A leaf at zero fuel must still exclude the entire remaining search.
The second answer compares that specific visitor with every earlier
original tick, including the visitor’s infinite tail.
[Checked example](../CollatzMarks/FiveExit/Example.lean)

## An exact family where the same partner catches up

If q ≡ 46 modulo 64, the two values q and 6q + 1 meet after eight
ordinary steps on each path. For q = 64m + 46 the common value is
54m + 40. This identity lifts the original partner formula to all k.
It gives an unconditionally smaller start and rules out the entire
class for a least failure. As before, the partner starts at

    (177147 n − 222485) / 262144.

At the new contact the original clock reads 12k+13 and its partner’s
clock reads 12k−16. The partner uses eleven fewer odd moves. The
difference between clocks is still 29.
[Clock proof](../CollatzMarks/FiveExit/Catch.lean)

To ask whether it was **first**, fix a nonnegative allowance d.
Require n modulo 3^d to be zero or one. In particular d = 0 works
for all starts in the family. The visitor’s number of halvings remains
unrestricted. The following table compares the two possibilities
when x reads 453 modulo 1,024.

| Repeats | x modulo 2,048 is 453 | x modulo 2,048 is 1,477 |
| ---: | --- | --- |
| 3–4 | First at 12k+8 | First at 12k+8 |
| 5–8 | First at 12k+10 | First at 12k+10 |
| 9 | First at 120 | First at 121 |
| ≥ 10 | None through 12k+13 | First at 12k+13 |

The last column is the catch-up family. Until nine repeats, a
different smaller visitor always gets there sooner. At nine the
lower residue wins by a tick. From ten onward the direction reverses.
[Short cases](../CollatzMarks/FiveExit/Sharp.lean) ·
[Switch at nine](../CollatzMarks/FiveExit/Flip.lean) ·
[Receiving client](../checks/FiveExitClient.lean)

The repeat count can be arbitrarily large even when the allowance
grows as floor(log₃ n). For every j ≥ 0, arbitrarily large starts in
the catch-up family first qualify at step 12j+121 with that allowance.
[The logarithmic statement](../CollatzMarks/FiveExit/First.lean)

## How the exclusion works

The key calculation compares a reverse path with the affine
coordinate 115x+227. At each observation time the observed
value z has a relation of the form

    2^(l+1) z = 9x + 19.

The relevant values of l are 4, 6, 8, 9 and 10, depending on the
exit and time. Multiplication by 115 leaves the same offset 71 in
every comparison. After l reverse shortcuts the reference coordinate
is integral. There is then a signed difference e between this
reference and 115 times the current candidate. When an inverse edge
is available it updates e to either 2e or (2e+115)/3.

* [The entry check](../CollatzMarks/FiveExit/Entry.lean) follows
  only the ternary-compatible branches. The exceptional case would already join the
  original just after the repeated blocks. The earlier protected
  interval excludes that contact.
* [The integer table](../CollatzMarks/FiveExit/Rule.lean) bounds the
  cost of the two transitions by factors 2 and 49/72. Zero weight
  marks excluded states. The checked implications keep every permitted
  state outside those holes. [The signed calculation](../CollatzMarks/FiveExit/Cost.lean)
  covers the other sign. The [generator](../scripts/make_weights.py)
  proposes weights. Lean verifies all required inequalities and
  the analytic tail without trusting the generator.
* [The growth comparison](../CollatzMarks/FiveExit/Ratio.lean)
  excludes every cheap, short arrival. For a longer path, cut at its
  last 5k+2 odd updates. The start of that suffix would already lie in
  [the protected interval](../CollatzMarks/FiveExit/Stop.lean).

To regenerate the table from the repository root, run
`python3 -B scripts/make_weights.py | cmp - CollatzMarks/FiveExit/Blocks.lean`.

## What remains

At k ≥ 9 the first 7k+10 binary digits of n can agree in both
cases, even with the same ternary label. One more bit resolves the
indicated deadline. The opposite reading occurs above every floor
and in every positive orbit component. For k ≥ 10 the [next three ticks](FORK.md) now have a complete answer. [Exact reduction](../CollatzMarks/FiveExit/Digit.lean)
