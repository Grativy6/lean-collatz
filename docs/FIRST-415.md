# The first meeting at 415

The [previous clock calculation](CLOCK-GAP.md) found a particular
smaller checkpoint that takes 430 steps to meet the original at step
415. It left open whether a different smaller checkpoint could arrive
at steps 387 through 414.

**At allowance six the first time is 415. Only one smaller checkpoint
can arrive by then, and its own clock must read 430.** This holds on
an infinite arithmetic progression. The bound on the checkpoint's
ordinary clock is a conclusion of the proof.

## Which starts and which clocks?

Let T be the ordinary Collatz step. It halves an even input or sends
an odd input to three times itself plus one. Write O(x,j) for the
number of odd inputs in j steps starting at x. Use

    n(t) = 852989 + 8957952t
    p(t) = 599081 + 6291456t
    A    = 340861967629252172858031802508078165085237597743218732974761629502196757.

Suppose t agrees with A modulo 2^237. Choose any q smaller than n(t)
and congruent to 5 modulo 12. Allow any natural j, and i ≤ 415, with
O(q,j) ≤ O(n(t),i) + 6. Then

    T^j(q) = T^i(n(t))

holds **if and only if** t agrees with A modulo 2^238, q = p(t),
i = 415 and j = 430. The [receiver theorem](../CollatzMarks/First158/Verdict.lean)
quantifies over q, i and j. The positive case uses 166 odd updates on
n(t) and 172 on p(t). At allowance five even the 415 deadline fails.

[Run the client](../checks/First158Client.lean) or
[try the pair](../scripts/first_158.py). The low 237 bits put the
starts on a common history of 249 shortcut parities. A shortcut at
an odd input includes the compulsory halving. On the arm missing
the last bit of A, even the best eligible path misses step 415.
Later times on that arm remain open here.

## Why the gap closes

The original reaches the top after 336 ordinary steps. It has
already used 166 odd updates. Its next 78 halvings take it to
step 414. A cheaper entrance anywhere along that earlier history
would also be visible at 414. Following a shared tail adds the
same number of odd updates to both sides.

A second test goes to step 416 on the positive arm. Here the
candidate meeting at 415 is followed by a halving. Any competing
visitor at 415 must still be present at 416, with the same
odd-move cost. These two even-length cuts let the proof reuse
the [ordinary-to-shortcut conversion](../CollatzMarks/AfterTurn/Rectangle.lean).

### 1. Price the actual suffix

For a block of d shortcuts with a odd inputs, write S for the
shortcut map. An integer offset c gives a balance of the form

    3^a (x + z) = 2^d S^d(x) + c.

The earlier square price P(z) is z² except that P(7) = 50.
The [new envelope](../CollatzMarks/First158/Envelope.lean) bounds

    8^a P(z) ≤ c² + 10 · 8^d.

Reading one shortcut backwards either keeps c or changes it to
(c + 2^(d−1)) / 3, if integral. The latter spends a factor of eight
of the remaining price. The [guard proof](../CollatzMarks/First158/Guard.lean)
checks both branches. A whole subtree can be closed when the envelope
already fits. The finite computation bounds a suffix and also covers
shorter paths that end inside it.

The [78-input check](../CollatzMarks/First158/Power.lean) uses
4^78 as the top price. The [80-input check](../CollatzMarks/First158/Limit.lean)
allows 4^81. They split into 72 and 85 pieces respectively for
kernel reduction. None uses a native computation as a proof.

### 2. Keep the opposing trajectory

The [lift](../CollatzMarks/First158/Lift.lean) retains an actual small
integer a. Its path halves even inputs and sends odd inputs to
(3a − 1)/2. The opposite sign cancels the visitor's additive term.
The bound now uses this path's exact starting value, length and odd
count. The earlier calculation kept an inequality where this one
also records the entrance and both clocks.

At 414, any new arrival has a projected start between 2 and 64 and
a projected length between 160 and 165. The number of odd updates
on that mirror fixes the number j still needed on the terminal
78-input block. Its input must satisfy 3^j(x + c) = 1 modulo 2^78.
These low bits already determine every parity of that block.
[None of the counts fits](../CollatzMarks/First158/Last.lean).
Offset one leads back to the two already excluded entrances
[at the top and the side](../CollatzMarks/First158/Cut.lean).

At 416, the analogous bounds allow projected starts through 512
and lengths 157 through 165. [Four cases](../CollatzMarks/First158/Table.lean)
pass the arithmetic filter.

| Projected start | Length | Possible earlier entrance, with x = T^20(n) |
| ---: | ---: | --- |
| 7 | 161 | 8(x + 1) − 7 |
| 13 | 162 | 16(x + 1) − 13 |
| 47 | 164 | 64(x + 1) − 47 |
| 107 | 165 | 128(x + 1) − 107 |

### 3. Test the four entrances

There are at most 14 odd updates left for the incoming prefix.
The [inverse check](../CollatzMarks/First158/Portals.lean) excludes
the last three rows. On the first, only p(t) can enter. It uses
32 ordinary steps, 14 of them odd. The [link back to the original
clock](../CollatzMarks/First158/Unique.lean) forces step 431 at the
second cut, hence 430 at the meeting. This is what upgrades one
witness to a uniqueness and minimum-price result.

## Replay

```sh
python3 -B scripts/first_158.py
python3 -B scripts/first_158.py --check
python3 -B scripts/side_step.py --rises 158
LEAN_NUM_THREADS=1 lake build CollatzMarks.First158.Verdict
lake env lean -DwarningAsError=true checks/First158Client.lean
```

The Python control uses a different integer bound for the reverse
branches, recomputes the mirror histories, and walks concrete
examples. The Lean proof supplies the universal quantifiers.

## Unresolved

The result fixes the first time on the positive arm at allowance six.
The [extension to larger allowances](ALLOWANCE.md) gives an exact
time when the ternary condition holds and shows why it matters.
The remaining members of address 852989 still need a general
argument. The 44,070-address count remains unchanged.
