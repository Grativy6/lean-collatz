# A smaller start by an exponential factor

[Changing the initial climb](CLIMBS.md) now handles some of the opposite readings below and gives an exact test for the allowed clock lengths under stated conditions.

For k ≥ 2 choose a positive u, and put

    n = 8^k u − 5
    p = 2^(2k−1) u − 1
    A = 3^(2k−1) u.

Then **2^(k+1) p < n**. The clocks below use ordinary steps,
including every halving. This construction gives a meeting. It
does not require that the selected visitor be first.

| Condition | Original clock | Visitor clock | Odd moves each |
| --- | ---: | ---: | ---: |
| A ≡ 31 mod 128 | 5k+9 | 4k+8 | 2k+3 |
| A ≡ 5,983 mod 8,192 | 5k+17 | 4k+16 | 2k+5 |

Both rows rule out n as the least positive failure. For any
fixed k, multiplication by 3^(2k−1) is invertible modulo either
power of two. This leaves infinitely many u in each row.
[First construction](../CollatzMarks/MinusFive/Bridge.lean) ·
[Second construction and two clocks](../checks/BridgeClient.lean)

## Why the paths meet

The negative-five path from n reaches 3A−5 after 5k
steps. The initial climb from p reaches A−1 after 4k−2.
For A = 128m+31 the next two calculations are

    384m+88   →  162m+40    in  9 steps, 3 odd
    128m+30   →  162m+40    in 10 steps, 4 odd.

The visitor had spent one fewer odd move before the comparison.
The extra one leaves the two counts equal.

At k = 23, u = 5 the original is 2,951,479,051,793,528,258,555
and p is 175,921,860,444,159. Both reach
18,695,260,096,141,994,499,226, in 124 and 100 steps respectively.
The smaller start is less than one part in 16,777,216 of the original.

## A failed comparison returns a familiar pair

Suppose only A ≡ 31 modulo 64 has been retained. The next bit
decides whether the displayed paths meet at 5k+9 and 4k+8.
If A = 128m+95 the same calculation leaves

    q = 27m+20         on the original path
    6q+1               on the visitor path.

These are precisely the two inputs of the
[eight-step identity](../CollatzMarks/FiveExit/Catch.lean).
When m ≡ 46 modulo 64 the identity applies. This is the second
row above. For k = 23, u = 6,725 the clocks miss at 124 and 100,
then agree at 132 and 108. The two new odd counts are 51.

The additional condition is sufficient. Failure of that test leaves
open when or whether this particular pair meets. No bound here
forces an arbitrary positive start into either row.
