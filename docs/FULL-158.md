# How 137 got its first meeting

For the fourth row of the [three-clock example](ALLOWANCE.md), a
smaller checkpoint was known to arrive at 430 on its own clock and
415 on the original clock. We could previously rule out only the
first 20 steps at allowance eleven. **415 is first.** The proof
now answers the same question for all 243 index residues and both
possible last bits, through every deadline from 0 to 415.

## The complete rule

Write n(t) = 852989 + 8957952t and use the ordinary map T, with
one tick for an even halving or an odd update 3x+1. A visitor p
is smaller than n(t) and congruent to 5 modulo 12. A meeting by
h at allowance d means

    T^j(p) = T^i(n(t)),    i ≤ h,    O(p,j) ≤ O(n(t),i)+d,

where O counts odd updates. There is no bound on j.

Let A be the [158-rise index](FIRST-415.md). Assume t agrees with
A modulo 2^237. Call the side agreeing modulo 2^238 the positive
arm. These conditions fix a long rise and the required subsequent
halvings. For d ≤ 11 and h ≤ 415, a meeting exists exactly when
one of the following rows applies.

| Index condition | Allowance | Earliest original tick | A visitor's tick |
| --- | ---: | ---: | ---: |
| t = 53 modulo 243, either arm | 11 | 3 | 31 |
| t = 150 modulo 243, either arm | 11 | 19 | 47 |
| Positive arm, when neither earlier row applies | 6 through 11 | 415 | 430 |

If no row applies there is no meeting by 415. A later meeting
is a separate question. On the positive arm at 137 modulo 243
the first time is 415 for every allowance from six through eleven.
The [verdict](../CollatzMarks/Full158/Verdict.lean) and
[receiving client](../checks/AllowanceClient.lean) give the exact
quantifiers. Uniqueness at the larger prices continues to require
the earlier argument's hypotheses.

## Where could a new visitor enter?

At tick 20 the original has value x = 1366328 + 14348907t.
If 2^r divides x+1, the next r odd steps each pair with one
halving. The resulting value y satisfies

    2^r (y+1) = 3^r (x+1).

The [transfer theorem](../CollatzMarks/Full158/Transfer.lean)
works for any such r, with no additional ternary condition. At
allowances through twelve, **the same visitor** could meet by
the top of this climb if and only if it could meet by tick 20.

For a positive rise level the endpoint is 2 modulo 3 and larger
than the original start. Every eligible incoming path must come
through its double. At that double there are two possibilities.
An odd predecessor returns to the preceding rise level. An even
predecessor would require reaching four times the endpoint.

[Short levels](../CollatzMarks/Full158/Lines.lean) check that
second possibility on affine lines, covering all higher digits
at once. At [level 30 and above](../CollatzMarks/Full158/Rise.lean)
the scale of the crossing allows at most fourteen even shortcut
inputs. The backward divisibility forces a price of at least
25 times 2^29, exceeding the available 16 times 2^28. So the
[preceding rise](../CollatzMarks/Full158/Peel.lean) is forced.
The same calculation handles the side entrance with one more
halving, whose base case is excluded separately.

## After the turn

Assume the indicated consecutive halvings are present after the
rise. The [fall theorem](../CollatzMarks/Full158/Fall.lean)
extends the transfer through **78 halvings whenever r ≥ 156**.
The old 78-input price bound and the [eleven-input allowance](../CollatzMarks/Full158/Width.lean)
bound the length of the mirror. A nontrivial entrance would need
a mirror of length r+e and starting offset a, with

    0 ≤ e ≤ 11,    5 ≤ a,    a² ≤ 2^(156+2e−r).

For r above 174 the inequalities are incompatible. For r from
156 through 174 the [checked table](../CollatzMarks/Full158/Window.lean)
rules out the remaining offsets using the forced last 78 input
parities. For other fall lengths the [growing bound](../CollatzMarks/Full158/Horizon.lean)
applies for allowances through eleven at even s with 3s+18 ≤ r.

At r = 158 the 78th halving is ordinary tick 414. On the next tick
an odd endpoint would require a visit to the previous value. On
the other arm the established visitor arrives at 415 with six
extra odd steps. This gives the table above.

## What survives a remainder?

The number sent is the original start **n(t) modulo m**. For a positive
modulus, consider every t in the 237-bit family sending that same
remainder. The [reader](../CollatzMarks/Full158/Reader.lean) checks
the two binary arms and 729 ternary residues. Through allowance
eleven the ternary part reduces to just 243 classes. Every
[compatible combination](../CollatzMarks/Full158/Fibres.lean) is
realized by arbitrarily large starts. The four outputs distinguish
a forced yes, a forced no, both answers and no compatible start.

Even the single question at d = 11, h = 415 requires a modulus
divisible by **2^250 · 3^12** to decide every reachable reading.
The same factor suffices for the whole table. This [sharpness
result](../CollatzMarks/Full158/Precision.lean) concerns ordinary
remainders. An individual reading can settle a question at
much lower precision.

```sh
python3 -B scripts/allowance.py --read 531441 463703 11 414
python3 -B scripts/allowance.py --read 531441 463703 11 415
python3 -B scripts/allowance.py --check
LEAN_NUM_THREADS=1 lake build CollatzMarks.Full158.Precision
lake env lean -DwarningAsError=true checks/AllowanceClient.lean
```

The first query returns no. At 415 the same remainder admits
both answers. The Python control supplies actual starts and replays
positive visitors. The lower bounds use the Lean proofs.

## Unresolved

[Allowance twelve](TWELVE.md) adds seventeen early classes and
keeps the first time of the 137 row at 415. The table for thirteen
remains open, as do the 44,070 parent
addresses and the unrestricted Collatz conjecture open.
