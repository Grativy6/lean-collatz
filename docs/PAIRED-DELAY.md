# A first meeting that can wait arbitrarily long

Fix **k ≥ 0** and any starting floor. There is a larger start n where
the first qualifying meeting with a smaller positive start occurs at
exactly **12k+41 ordinary steps**, even allowing the visitor up to
**floor(log₃ n)** additional odd operations. The original has not
dropped below n by then.

The visitor has its own clock. One explicit partner takes **12k+12**
ordinary steps and uses **eleven fewer odd operations**. The formula is

    p = (177147 n − 222485) / 262144.

This division is exact on the constructed family.
[Full quantified statement](../CollatzMarks/Beyond/Logarithm.lean) ·
[Ordinary clocks](../CollatzMarks/Beyond/First.lean) ·
[Receiving client](../checks/BeyondClient.lean)

## Two starts, one missing bit

Take the ordinary rule that sends an even input to its half and an odd
input x to 3x+1. At allowance d, count a visitor when its path reaches
the same value having used at most d more odd moves than the original
at that point. All positive starts below n and all their possible
clocks are eligible.

| Start | Low 25 bits as an integer | Allowance | Through step 41 |
| ---: | ---: | ---: | --- |
| 1,568,303 | 1,568,303 | 0 | First meeting at step 41 |
| 35,122,735 | 1,568,303 | 0 | No meeting |

For the first row, **1,059,799** reaches **2,011,966** in 12 steps.
The odd counts are 16 and 5. The second row says nothing about step 42.
The example uses zero extra moves. The logarithmic theorem above
uses a separate family of starts.

## How the two clocks stay together

A rung combines an odd step with its mandatory halving. A climb ends
when the last rung has an even result. One more halving takes us to the
next odd base on a single exit. Repeat a four-rung climb then a one-rung
climb, each with a single exit. Each block takes twelve ordinary steps
and satisfies

    128 x' = 243 x + 227
    128 (115 x' + 227) = 243 (115 x + 227).

So b repetitions occur precisely when 2^(7b+1) divides 115n+227.
No fixed positive n repeats this block forever. Pick b = k+3.
The companion uses three rungs then two for the first k blocks.
It spends the same five odd operations and seven halvings per block
but its constant is 251. Shifting the two coordinates gives the
formula for p. A final block brings the paths together when the
original's terminal base is 21 modulo 32.
[Recognition](../CollatzMarks/Beyond/Pairs.lean) ·
[Partner](../CollatzMarks/Beyond/Partner.lean) ·
[Final block](../CollatzMarks/Beyond/Join.lean)

## Why nobody arrives sooner

The [protected interval](../CollatzMarks/Beyond/Band.lean) follows a
moving value x while the visitor must still start below the initial n.
At every binary scale L it excludes odd targets y with

    Lx ≤ y,    y+1 ≤ L(x+1+u).

The current x itself is also protected. Here u is an exact rational
width. An odd rung can multiply u by 3/2. An extra halving can carry
width (u−1)/2 when the height and the first scale are checked.
A four-rung climb can hand width 2 to the one-rung climb and receive
width 1 back. This is enough to repeat the argument indefinitely
across finite words.
[Odd step](../CollatzMarks/Beyond/Rise.lean) ·
[Halving](../CollatzMarks/Beyond/Fall.lean) ·
[More words](../CollatzMarks/Beyond/Chain.lean)

For starts reading zero or one modulo 3^d, the first 12b+4 steps have
no qualifying visitor when the terminal base reads 5 modulo 16.
At the next step the answer is yes for 21 modulo 32 and no for 5.
The low 7b+4 bits can agree on the two outcomes with the ternary
label held fixed. The next bit settles the answer. The opposite case
occurs above any floor, even in any specified positive orbit component.
[Last four steps](../CollatzMarks/Beyond/Four.lean) ·
[Opposite answer](../CollatzMarks/Beyond/Bit.lean)

For the logarithmic statement use n = 3^d+6, d ≥ 2. The orbits under
the shortcut map from 1 through 6 never exceed 8. That finite fact
gives the initial protected interval at price d. Powers of nine can
select the required binary digits above 7 modulo 8 after adding six.
The construction works for arbitrarily large d.
[Six](../CollatzMarks/Beyond/Six.lean) ·
[One digit at a time](../CollatzMarks/Beyond/Powers.lean)

## The shorter experiment that led here

After just two exact climbs r and s with a single exit between them,
let H = 2r+2s+2 and Y be the second peak at H−1.
For r ≥ 4, r+s ≥ 7 and n modulo 3^d at most 1, no visitor enters
through H+1. At H+2, a visitor exists exactly when 16 divides Y and
either r+s ≤ 9 or the lengths are 9 and 1. For that exception,
12,799 reaches 46,132 at step 24. The first odd predecessor 15,377
is too large, but **10,251 → 30,754 → 15,377 → 46,132** works.
[All lengths](../CollatzMarks/Beyond/Open.lean) ·
[Exceptional case](../CollatzMarks/Beyond/Ninth.lean)

## What remains open

The formulas exclude those starts as possible least failures. They
give no universal deadline for a smaller partner. Proving convergence
even just on the still-open half of the repeated family above an
arbitrary floor would settle ordinary Collatz. [Reduction](../CollatzMarks/Beyond/Bit.lean)
