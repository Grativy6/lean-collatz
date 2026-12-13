# A smaller partner hiding two places away

Take an ordinary Collatz start

    n = 8^k u − 5,     k ≥ 10,     9^k u ≡ 15 (mod 16).

Equivalently, u ends in 15 modulo 16 when k is even, and 7
modulo 16 when k is odd. This gives an infinite family at
every repeat length. On this family **n and n−2 meet at
exactly the same clock reading, 5k+4**. No smaller start
enters earlier with at most as many odd moves as the original.
The original stays at or above n through that meeting.

This rules out the entire family as a least positive failure.
A path could still fail alongside its smaller partner. The
unrestricted conjecture remains open.

[First meeting](../CollatzMarks/FourGuests/First.lean) ·
[Unbounded visitor times](../CollatzMarks/FourGuests/Minimum.lean) ·
[Client](../checks/GuestClient.lean)

## Seeing the collision

Write 9^k u = 8v+7, where v is odd. After 5k ordinary steps
the two starts are two units apart. Compare the last four ticks.

| Tick | From n | From n−2 |
| --- | ---: | ---: |
| 5k | 8v+2 | 8v |
| 5k+1 | 4v+1 | 4v |
| 5k+2 | 12v+4 | 2v |
| 5k+3 | 6v+2 | v |
| 5k+4 | 3v+1 | 3v+1 |

The two paths follow different phases of the same
[negative-five cycle](MINUS-FIVE.md). The final table proves a
meeting once the starts are known. Ruling out earlier visitors
uses a separate argument that covers all their possible clocks.
[The two final edges](../CollatzMarks/FourGuests/Window.lean)

## How many different starts get there?

At allowance d, a qualifying visitor starts at a positive p below n.
Its clock is independent. By the meeting, its odd count can exceed
the original's count by at most d. Halvings are unrestricted.

With d = 0, the first meeting is always at 5k+4. These four entries
are always present. The original uses 2k+1 odd moves.

| Start | Visitor steps | Odd moves |
| --- | ---: | ---: |
| 3(n+5)/4 − 5 | 5k+1 | 2k |
| 27(n+5)/32 − 5 | 5k−4 | 2k−2 |
| 243(n+5)/256 − 5 | 5k−9 | 2k−4 |
| n−2 | 5k+4 | 2k+1 |

Three short routes drop out as the repeat count grows.

| Extra start | Visitor steps | Odd moves | Present for k |
| --- | ---: | ---: | --- |
| v | 1 | 1 | 10–17 |
| 2v | 2 | 1 | 10–11 |
| (4v−1)/3 | 4 | 2 | 10–15 |

Consequently the zero-allowance counts are **7, 6, 5, 4** at
10–11, 12–15, 16–17 and 18 or more repeats respectively. The
[distinctness proof](../CollatzMarks/FourGuests/Distinct.lean)
rules out counting a starting number twice.
[Exact list](../CollatzMarks/FourGuests/Levels.lean)

## Spend one extra odd move

| n modulo 3 | First original tick | What changes at the first meeting |
| --- | ---: | --- |
| 0 | 5k+4 | Same entries |
| 1 | 5k+4 | Add (2n−5)/3 at 5k+6 visitor steps and 2k+2 odd moves |
| 2 | 0 | (2n−1)/3 alone reaches n in two steps |

The extra visitor on the middle row reaches 2(n−2), then n−2.
It follows the rest of the path shown above, two ticks behind.
On the bottom row the visitor instead reaches 2n, then n.
The [receiving client](../checks/GuestClient.lean) proves uniqueness
at tick zero. These are statements about the **first** meeting.
They do not list all later visits.

## Why this is the entire list

At 5k+4, the incoming edge from 6v+2 is already protected. Undoing
the other edge leads to v. Removing four halvings leaves the three
short possibilities or a longer path through 16v. Lift that point
to the negative path using 16v+14 = 2·3^(2k)u.

The [quadratic estimate](../CollatzMarks/FourGuests/Narrow.lean)
leaves only 5 and 7 as starting shadow magnitudes. On the 5 phase,
moving back one period multiplies the displaced start p+5 by 9/8.
Only the first three choices still fit. The 7 phase contributes n−2.
[All possible routes](../CollatzMarks/FourGuests/Routes.lean) ·
[Realizing them](../CollatzMarks/FourGuests/Starts.lean)

If there is one extra odd move, remove the suffix containing the
last 2k odd moves before the four halvings. The same argument
forces its start to be n−2. The one-odd prefix then has exactly
two steps. [Extra-move proof](../CollatzMarks/FourGuests/Extra.lean)

For every k ≥ 18 and every fixed number of low binary digits, two
arbitrarily large starts in this family can agree on those digits
and the first clock but have four versus five visitors at allowance
one. Both can be chosen in any prescribed positive orbit component.
[The missing trit](../CollatzMarks/FourGuests/Digits.lean)

This is a local count for a specific family. It does not change the
earlier census of checkpoint classes.
