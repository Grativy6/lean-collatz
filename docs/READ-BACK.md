# Reading a swap backwards

When two ordinary Collatz paths trade places, what information does a later reader need to identify the original pair? This chapter treats the two arithmetic families in [Roll.Return](../CollatzMarks/Roll/Directed.lean). Both use the same number of ordinary steps on the two paths. The sender is the original parameter q. The two starts of its pair are X(q) = 18q + 13 and Y(q) = 3q + 2.

[Jump to the smaller partner](#a-smaller-partner-at-cost-thirteen) · [What remains open](#what-remains-open) · [Checked examples](../checks/SwapReturnClient.lean)

## One destination, two senders

A single swap ended at w = 7,260,864. Both of these histories fit.

| Sender q | Ordinary steps on each side | Passes the original static screen |
| ---: | ---: | --- |
| 34,421,876 | 10 | No |
| 15,298,611 | 14 | Yes |

After the swap the two numbers are Y(w) and X(w). They agree at 6,892,150 another twelve steps later. The first equal-time meetings occur at steps 22 and 26 respectively. The second sender comes from the original start 6,367,231, which reaches 1 by ordinary step 271.

Run these commands in the checkout. The [reader](../scripts/swap_reader.py) uses the Python standard library and the adjacent exit reader.

```sh
python3 -B scripts/swap_reader.py 7260864 --turns 1
python3 -B scripts/swap_reader.py 7260864 --clock 14
python3 -B scripts/swap_reader.py 55908 --turns 2
```

The raw list and the list after the static screen stay separate. Use the latter only if the sender was actually required to pass that screen. A zero-length list signals no compatible history in these two families. It says nothing about other ways of reaching a value.

## Why one bit covers any number of swaps

The [origin decoder](../CollatzMarks/Origin.lean) can be used on the destination w. When it returns a start n and an excess run length r, the two inverse formulas are as follows.

| When available | Sender | Time |
| --- | --- | --- |
| n is 7 modulo 24 and r is positive | 16 floor(n/24) + 4 | 6 + 2r |
| n is 67 modulo 108 | 32 floor(n/108) + 19 | 10 + 2r |

There are no other senders within this return relation. When both exist they have the forms 144j + 116 and 64j + 51 with the same j. Only one can itself be the destination of an earlier swap. The restrictions modulo 27 on possible destinations rule out the other. That is why ambiguity cannot double at every step.

[Backtrack.lean](../CollatzMarks/Backtrack.lean) proves that at a fixed positive swap count, two distinct histories must differ at the first swap, with opposite sender parity and four ordinary steps between the total times. Both possibilities occur for every positive length and arbitrarily large senders, even with all four original trajectories converging. Knowing sender parity therefore suffices, and sometimes one bit is necessary.

A longer chain into the same destination takes at least four more steps. Exact total time thus determines both length and sender whenever a history exists. If both possible senders have to pass the original static screen, the count and destination suffice. [Sender.lean](../CollatzMarks/Sender.lean) implements the finite inverse and proves that it lists exactly the permitted histories.

The full destination matters. Low digits of a meeting value are a different receipt.

## A smaller partner at cost thirteen

The [single-even exit](ONE-MORE-BIT.md) has an opening run of r + 2 odd shortcut inputs. A shortcut performs the halving together with an odd update. The original swap calculation reaches an offset, follows s further odd inputs and either meets or swaps. Its cost is r + s + h, with h given below.

| Entry | h | Companion to the swapped point | Ordinary steps from companion | Smaller than original n exactly when |
| --- | ---: | --- | ---: | --- |
| q = 16a + 4 | 3 | 6a + 1 | 2s + 5 | r ≤ 9 |
| q = 32a + 19 | 4 | 27a + 16 | 2s + 3 | r ≤ 7 |

[The rewind proof](../CollatzMarks/Rewind.lean) recovers that companion without a bound on s. At q = 21,743,700, the original 20,361,727 and the companion 8,153,887 meet at 46,438,940 after 35 and 13 ordinary steps. Both the meeting value and its immediate odd parent exceed the original start. This whole [affine family](../CollatzMarks/NewTests.lean) passed the earlier depth-six test.

At cost 13 two cases still need a comparison after these exclusions. The swapped value is 3w + 2 and its two-step parent p is 2w + 1. For n above the verified floor the parent satisfies 72p ≤ 73n. If its own path goes below p within 64 shortcuts, the path has also passed below n by then. [Near.lean](../CollatzMarks/Near.lean) proves this for every n at least 1,024 with that ratio bound. The membership and meeting proofs then apply the result to the actual swap.

The limit is sharp. The [constructed family](../CollatzMarks/NearEdge.lean) gives p and n with no dip below p through shortcut 64. At shortcut 65 the value is strictly between n and p. At shortcut 66 it is below both. Arbitrarily large examples can be chosen to meet the orbit of any specified positive number. The [combined test](../CollatzMarks/NewTests.lean) remains open on this family through depth 84 from n and rejects it at 85. The clocks start at different numbers.

```sh
python3 -B scripts/swap_reader.py --check-q 21743700 --depth 6
python3 -B scripts/swap_reader.py --check-q 27797316 --depth 10
python3 -B scripts/swap_reader.py --check-q 603886268961652471106400708 --depth 84
python3 -B scripts/swap_reader.py --check-q 603886268961652471106400708 --depth 85
```

Here `passed` is the old exit test and `retained` adds the direct, swap, parent and scheduled checks. Rejection rules out the proposed least-failure mechanism. A surviving input remains unresolved by that test.

## What remains open

**Directed question.** Suppose one side of a pair reached 1 while the other never did. Following a swap consumes part of the successful side’s finite clock, even when the new parameter increases. Room B proved that the chain must eventually leave the two original families. [Front.lean](../CollatzMarks/Front.lean) combines this with the original start, Room A’s eight-odd-update test and the width-64 comparison. On a retained terminal case, an even number of swaps needs the implication from Y to X, and an odd number needs the reverse. Proving all those implications is still equivalent to ordinary Collatz.

**Independent clocks.** Among all disagreements, take one with the shortest successful clock. The two paths cannot meet values v and 3v + 2, with v equal to two modulo three, in either order at any two times. Otherwise [Crossing.lean](../CollatzMarks/Crossing.lean) constructs a meeting or a shorter disagreement. The [finite test](../CollatzMarks/Offsets.lean) leaves 845 of 1,024 residues at depth ten for the resulting **two-way** question. This count cannot be combined arithmetically with the earlier one-way count. One family outside the original two, q = 512a + 192, first agrees at equal ordinary step 12 at the value 486a + 184.

**Conditional cycle comparison.** Room A’s [seven disjoint bands](../CollatzMarks/Ternary/Bands.lean) remove at least 2,024,787,800,822,832 actual entries after both earlier room tests. The new upper bound is 182,279,202,480,607,855. The cardinality proof is unconditional. The corresponding period lower bound of 217,976,794,617 still needs the convergence floor through 2^71 and settlement of every remaining candidate.

## Replay

```sh
lake build CollatzMarks CollatzMarks.Audit
lake env lean -DwarningAsError=true checks/SwapReturnClient.lean
python3 -B scripts/swap_reader.py --check
python3 -B scripts/swap_reader.py --board
```

The board is a finite input for the optional CLEAN PEACHES reader. The general statements are proved in Lean. On 11 December 2026 Hearthline coordinated this local work for Chris Pang. Room A supplied the Ternary modules and Room B the Directed, LateSwap and Projection modules under Roll.
