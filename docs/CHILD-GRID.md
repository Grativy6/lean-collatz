# Which child is still open?

Start with a binary row, say **27 modulo 262144**. One more binary digit splits it into two children, 27 and 262171 modulo 524288. A test of the first possible consecutive failure may discard one child without discarding the whole parent.

| Same binary row | Ternary label modulo 2187 | Low child | High child |
| ---: | ---: | --- | --- |
| 27 | 0 | Open | Open |
| 27 | 181 | Open | Ruled out |
| 27 | 819 | Ruled out | Ruled out |

A label here describes k, the half of a possible first failed pair (2k, 2k+1). An open child means only that these particular tests left it in the table.

[A later test](QUARTER-RETURN.md) removes 1,115 additional child labels from the same period. The original table and its counts below are the inputs to that step.

## Check the middle row by hand

Both 181927963 and 755236891 have the parent reading (27, 181). The first is low. The second is high. The high child meets a smaller positive start.

| Start | Ordinary steps | Common value |
| ---: | ---: | ---: |
| 755236891 | 32 | 2296622369 |
| 530427007 | 47 | 2296622369 |

[ChildExample](../checks/ChildExample.lean) checks the concrete meeting and the entire family. For each natural q the starts 382205952q + 373030939 and 268435456q + 261991551 meet at 1162261467q + 1134360902 with those same clocks. The displayed example has q = 1. This particular route uses just six trits. Its negative control rejects applying it unchanged to the low child.

To check this example after installing the project dependencies, use `python3 -B scripts/replay_children.py --example`.

## What can you predict before reading the trits?

For any of these 4,600 binary rows, suppose you already know that **exactly one child is open**. You can tell which child it is from the binary row alone. The full ternary label is still relevant to whether that premise holds.

To see the direction, write U for the shortcut, which halves an even integer and takes (3x+1)/2 on an odd integer. After 18 shortcuts the two lifts have opposite parity. Usually the remaining child has an odd reading there. The three exceptions are **20123, 76539 and 236199**. In those rows the remaining child has an even reading when the decision is one-sided. These three rows account for 22 one-sided labels in all.

[Direction](../CollatzMarks/Mixed/Nested.lean) checks that each trit test on one child is covered by a test on the other, in the proposed direction. [Observation](../CollatzMarks/Mixed/Observation.lean) converts the bit into a parity statement at shortcut time 18. [The finite check](../checks/ChildDirection.lean) validates every row. The rule is specific to this table. An open label supplies no evidence that the conjecture fails.

## The count

The two-lift table starts from the [earlier binary and ternary filters](PAIR-ARRIVAL.md). It evaluates both children of **every** parent, including those previously excluded. The period of the pair start doubles to 2,293,235,712.

| Recorded outcome | Parent labels | Children still open |
| --- | ---: | ---: |
| Both open | 4,264,251 | 8,528,502 |
| Only the low child ruled out | 408,506 | 408,506 |
| Only the high child ruled out | 410,170 | 410,170 |
| Both ruled out | 23,073 | 0 |
| **Total** | **5,106,000** | **9,347,178** |

At the same resolution the [previous upper bound](WHICH-DIGIT.md) is 2 × 5,082,927 = 10,165,854. Counting the 818,676 partial decisions removes about 8.05% of those child labels. These are exact counts for the proposed table and an upper bound on addresses for a possible first failure.

## Why the count is checkable

* [The parent list](../checks/ChildParents.lean) and [the ternary list](../checks/ChildColumns.lean) are certified equal to the original computed lists before any reuse.
* [Assignments](../checks/ChildAssignments.lean) check all proposed routes for each of 9,200 children. [Exact counts](../checks/ChildExact.lean) reuse just 59 distinct combinations of ternary tests and claimed counts. [Batch](../CollatzMarks/Mixed/Batch.lean) proves concatenation restores the full obligation.
* [Tally](../CollatzMarks/Mixed/Tally.lean) proves how the two actual filters combine. Inclusion makes the smaller surviving list the intersection. The difference in their sizes gives the partial count.
* [ChildCensus](../checks/ChildCensus.lean) puts them together. `split_count` and `partial_hits` count the outcomes. `forced` gives the conditional parity. `limit` and `enough` bound the grid and reduce the ordinary conjecture to the remaining addresses. No implication in this file assumes a counterexample exists.

## Replay

Use the pinned toolchain with the project dependencies already installed. The [generator](../scripts/child_grid.py) emits claims. Only Lean certifies them.

```sh
python3 -B scripts/child_grid.py --check
python3 -B scripts/replay_children.py
```

The second command runs the generator check again, builds the supporting library, compiles the six numerical clients and the later quarter refinement in a temporary directory and replays them in the Lean module checker. Run it separately from other large proofs. The largest individual stage on Dust used about 15.3 GiB of resident memory. The [ordinary conjecture](../README.md) is still open.
