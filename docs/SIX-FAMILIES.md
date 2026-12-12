# Six ways to swap

**What does the clock tell us?** In the [two-family system](READ-BACK.md), the destination and elapsed time identify the sender. Give that same clock four more kinds of moves and the following pair of histories becomes possible.

| Sender q | Route | Swaps | Ordinary steps on each side | Arrival w |
| ---: | --- | ---: | ---: | ---: |
| 50,307,747 | EABA | 4 | 45 | 112,047 |
| 301,846,464 | DAAF | 4 | 45 | 112,047 |

Run this in the checkout with Python 3.

```sh
python3 -B scripts/wide_reader.py 112047 --turns 4 --clock 45
python3 -B scripts/wide_reader.py
```

Each q starts two paths at X(q) = 18q + 13 and Y(q) = 3q + 2. A swap ends at Y(w) and X(w), in that order. Four swaps put them back in order. The receipt identifies both numbers at the far end, **2,016,859 and 336,143**. It leaves the sender open. The [reader](../scripts/wide_reader.py) reconstructs both histories and runs the ordinary Collatz rule forward to check each edge.

Duration without swap count loses even the ordering. Senders 96,516 and 16,083 both give w = 402 in 26 steps. The first swaps three times and the second twice. The outputs are (1,208, 7,249) and (7,249, 1,208).

## Where the six moves come from

[Wide.entry and inverse](../CollatzMarks/Wide.lean) give these arithmetic families for every nonnegative a.

| Letter | Sender q | Intermediate v | Time before adding 2s |
| --- | --- | --- | ---: |
| A | 16a + 4 | 27a + 8 | 8 |
| B | 32a + 19 | 81a + 50 | 10 |
| C | 64a + 60 | 81a + 77 | 11 |
| D | 128a + 64 | 81a + 41 | 12 |
| E | 128a + 35 | 243a + 68 | 13 |
| F | 128a + 103 | 243a + 197 | 13 |

The left path hits v and the right path hits 3v + 2 one ordinary step later. To swap, require 3ˢ(v + 1) = 2ˢ(12w + 9) with s and w natural. The time is the last column plus 2s. There is no bound on s. An entry by itself need not swap.

[Wide.persistent](../CollatzMarks/WideCollision.lean) builds pairs above any chosen lower bound with 4 + k swaps, time 45 + 8k and a common destination, for every natural k. Both senders pass the previous depth-six test. All four paths in these examples reach one. This rules out identifying the sender from that receipt even among convergent examples.

## What still follows

The original numbers for the displayed histories are 357,743,983 and 3,219,695,623. They meet after 54 and 52 ordinary steps respectively. [Wide.handoff](../CollatzMarks/WideCollision.lean) extends this to an infinite family.

[Wide.discharge](../CollatzMarks/WideGuard.lean) works on any of the six entries. In the [source representation](../CollatzMarks/Origin.lean), the original run has r + 2 initial odd steps under the shortcut rule. For r at most seven, x = (v − 2)/3 is smaller than the original n and prime to three. The offset either leads to convergence or gives a meeting with a smaller start prime to three. Either outcome excludes a least failing unit here.

Consequently a least failure in one of the six families needs r at least eight. Then 3⁸ divides 4q + 3, forcing q ≡ 4,920 modulo 6,561. We retain this exception. On the same 839,808 possible residues of q, the original static screen kept 296,865. The new screen keeps **284,810**, removing **12,055**. [WideCount](../CollatzMarks/WideCount.lean) proves the three counts by separating the binary and ternary residues. The Python check enumerates the full grid independently.

These are static q classes. They cannot be subtracted from the earlier count of homes for the original starting number, or counted again against later filters. Both example senders pass the old depth-six test and fail the new static one. They say nothing about uniqueness after that new screen.

## What remains open

[Wide.transfer](../CollatzMarks/WideGuard.lean) reduces ordinary Collatz to the following implication on the retained inputs, for any chosen depth function. If Y(q) reaches one, X(q) reaches one. The implication is still open. [The upstream type check](../checks/AgainstUpstream.lean) checks the equivalence and rejects treating the equivalence as a proof of Collatz.

```sh
lake build CollatzMarks CollatzMarks.Audit
lake env leanchecker --verbose CollatzMarks.Wide CollatzMarks.WideCollision CollatzMarks.WideGuard CollatzMarks.WideCount
```
