# One deadline, three answers

After k repetitions of the four-and-one climb, write x for
the value at ordinary step 12k. [The previous comparison](EXIT-FIVE.md)
left one side clear through step 12k+13. On that side

    x = 2048m + 453,    k ≥ 10.

At step 12k+13 the value is **9m+2**. What happens over the next
three steps? The table gives first meetings with any positive start
below n. The visitor can use any number of halvings and up to d
additional odd moves relative to the original at the meeting. Assume
n has remainder 0 or 1 modulo 3^d. Choosing d = 0 covers every n.

| Repeats k | First at 12k+14 | First at 12k+16 | Remaining cases |
| --- | --- | --- | --- |
| 10 | m ≡ 2 mod 4 | m ≡ 3 mod 8 | Clear through 136 |
| 11 | m ≡ 2 mod 4 | None | Clear through 148 |
| 12–14 | None | m ≡ 14 mod 16 | Clear through 12k+16 |
| 15 onward | None | None | Clear through 12k+16 |

No first meeting occurs at 12k+15 under these hypotheses. The
positive cells cover 6, 4, 1, 1, 1 and then 0 of the sixteen
refinements of this one branch. Each positive cell excludes a
least failing start regardless of its ternary label, by taking d = 0.
The table also holds at d = floor(log₃ n) for starts n = 3^d+6
in this family with d ≥ 2.
[Classification](../CollatzMarks/FiveExit/Schedule.lean) ·
[Client and counts](../checks/ForkClient.lean)

## The visitor needs its own clock

For k from 12 to 14 set m = 16v+14. Three halvings carry
9m+2 = 144v+128 to 18v+16. Two ways in are immediately visible.

    6v+5 → 18v+16
    4v+3 → 12v+10 → 6v+5 → 18v+16

At 12 and 13 repeats the shortest visitor clock is one. At 14
the direct predecessor is already too large, while 4v+3 still
fits. Every smaller visitor needs at least three ticks, even
if the odd-move restriction is lifted. The original stays at or
above n through the meeting in all three cases.

With 14 repeats, n = 10263389785114790071111801353268783 has its
first qualifying meeting at step **184**. The visitor
9895759560924252121858477772073495 takes three steps.
[Minimality proof](../CollatzMarks/FiveExit/Shortest.lean) ·
[Arrival calculations](../CollatzMarks/FiveExit/Arrivals.lean)

## How far down the record?

After the 7k+11 low bits fixing this branch, the exact number of
further consecutive low bits needed in the worst case is 3, 2, 4
or 0 respectively for the four rows of the table. Whenever that
number is positive, one fewer bit allows opposite answers above
any floor in any chosen positive orbit component. Even the trits
can stay fixed. [Realizability and sharpness](../CollatzMarks/FiveExit/Read.lean)

## Why a finite calculation can cover arbitrary visitor times

The [reverse tree](../CollatzMarks/FiveExit/Entry.lean) carries an
affine offset and checks a new congruence modulo a power of three
before keeping an odd predecessor. All surviving short paths must
obey a growth bound. At the cut, each live path either returns to
an already excluded earlier meeting or has a signed difference
with a certified weight. The [transition inequalities](../CollatzMarks/FiveExit/Cost.lean)
then cover any number of remaining steps by induction.

The second sign needs a sharper estimate than the old coarse
bound. [Fifty exceptions](../CollatzMarks/FiveExit/Under.lean)
suffice for the new linear bound. When the visitor uses more
odd moves than the prefix, cut off the suffix with the same
odd count. Its first step is odd. The added one in 3p+1 buys the
rounding margin needed by the [wider protected interval](../CollatzMarks/FiveExit/Buffer.lean).
For odd n divisible by 3^d, with n > 3 and d positive,
every width strictly below 2 works. Width 2 admits n+2 from
the smaller start 2(n/3)+1.

[All endpoint guards](../CollatzMarks/FiveExit/Guard.lean) ·
[Fixed-tail inequalities](../CollatzMarks/FiveExit/Ratio.lean) ·
[Unrestricted halving count](../CollatzMarks/FiveExit/Stop.lean)

The table ends at a finite deadline. The later arrival question
and the unrestricted conjecture remain open.
