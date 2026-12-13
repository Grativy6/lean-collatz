# The visitor who gets there at zero

Start the ordinary Collatz map at **6,240,032,681**. After
31 steps, including 12 odd updates, it reaches **6,325,167,101**.
Both numbers are 5 modulo 12. The larger start can stay put.
Its clock reads zero.

This works on an infinite family. The [Lean proof](../CollatzMarks/Full158/Direct.lean)
gives the exact formula for every natural q.

    t = 706 + 729q
    n = 852989 + 8957952t = 6325167101 + 6530347008q
    p = 6240032681 + 6442450944q
    T^31(p) = n

Among **all** t in the even-index family n(t) and **all** smaller
5-modulo-12 checkpoints, those are the only direct visits within
12 odd updates. They require exactly 12 and the visitor clock must
read 31. The proof imposes no ordinary time limit on the visitor.

## The seventeen additional classes

Allow the smaller checkpoint to spend up to twelve more odd steps
than the original at a shared value. Each path keeps its own clock.
For every t, the [first twenty steps](../CollatzMarks/Full158/Twelve.lean)
now have this complete classification. The entries are t modulo 729.

| First original tick | Carried over from eleven | New at twelve |
| ---: | --- | --- |
| 0 | None | 706 |
| 3 | 53, 296, 539 | 260, 269, 342, 350, 431, 506, 620, 670 |
| 19 | 150, 393, 636 | 114, 123, 204, 285, 360, 474, 524, 561 |

Every unlisted residue misses through 20 at this budget. The six
old residues are the lifts of two classes modulo 243. The other
seventeen have a first meeting here at the new budget. These are
classes of the index t within one parent address.

* [Split around the two old classes](../CollatzMarks/Full158/Groups.lean).
  Every remaining index belongs to a checked branch. If it can
  meet by 19, the inverse calculation forces membership in the table.
  A meeting first noticed at 20 can be [pulled back to 19](../CollatzMarks/Allowance/Early.lean).
* [Check the smaller starts](../CollatzMarks/Full158/Join.lean).
  The [affine calculation](../CollatzMarks/Full158/Offer.lean)
  lifts the odd and even pattern from a representative to all
  higher members.
* [Exclude all earlier arrivals](../CollatzMarks/Full158/Gates.lean).
  At ticks 2 and 18 the certificate checks every eligible competitor
  against the actual price. Tick zero needs no earlier exclusion.

For each of these 23 classes the meeting rules out a least
failing checkpoint. If n were the least failing checkpoint then p
would reach 1. Their paths share a value, so n would reach 1 too.
This is a conditional descent argument. It leaves the convergence
of both paths open unless their smaller continuation is known.

## The 158-rise family

On the [237-bit family](FULL-158.md), the first three rows decide
all meetings through 414 at allowance twelve. At 415 only the
positive binary arm gains a visit. The known partner takes 430
steps. In particular the [137 row](../CollatzMarks/Full158/Complete.lean)
remains first at 415 on that arm. Its three lifts 137, 380 and 623
all miss the early table.

A single remainder of the original start answers every deadline
through 415 at each allowance through twelve on this family if and
only if its modulus is divisible by **2^250 times 3^13**. Even the
single question at allowance twelve and deadline 415 requires that
whole factor for a uniform decoder. [Proof](../CollatzMarks/Full158/Exact.lean).

## A missing trit you can check

These commands ask whether a smaller checkpoint can reach the
original itself within twelve odd updates. Send only a remainder
of the original start from the 237-bit family.

```sh
python3 -B scripts/allowance.py --read 531441 487760 12 0
python3 -B scripts/allowance.py --read 1594323 487760 12 0
python3 -B scripts/allowance.py --read 1594323 1019201 12 0
```

At 3^12 the first reading admits both a yes and a no. Python
returns an actual example of each. At 3^13 the next digit splits
them into yes and no respectively. The [reachability proof](../CollatzMarks/Full158/Fibres.lean)
allows arbitrarily large starts for each compatible cell.

```sh
python3 -B scripts/allowance.py --check
LEAN_NUM_THREADS=1 lake build CollatzMarks.Full158.Exact
lake env lean -DwarningAsError=true checks/AllowanceClient.lean
```

## Unresolved

Which of the 706 remaining residues first gains a visitor at
thirteen? What happens past 415 on the opposite arm? The 44,070
parent addresses remain, and unrestricted Collatz is still open.
