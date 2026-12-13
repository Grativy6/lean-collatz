# One more tick

On the ordinary Collatz clock, **4,495,481** first gets a smaller visitor at tick four. Its visitor starts at **2,806,505**, takes 24 ordinary steps and arrives at **10,114,834**. Both starting numbers leave remainder 5 modulo 12. Each halving takes its own tick. At the meeting the visitor may have used up to twelve more odd moves than the original.

```sh
python3 -B scripts/fourth_cut.py --target 4495481
python3 -B scripts/fourth_cut.py --check
lake build CollatzMarks.Fourth.Exit CollatzMarks.Fourth.Records CollatzMarks.VisitRay.Seventeen
lake env lean -DwarningAsError=true checks/FourthClient.lean
```

The [client](../checks/FourthClient.lean) proves the same first target tick for **4,495,481 + 25,509,168k** for every natural k. The 24 visitor ticks describe one witness for k = 0. We make no claim that its clock is minimal.

## Which starts are excluded from being the least failure?

A least failing checkpoint cannot meet a smaller checkpoint. Following the smaller trajectory would lead to 1. The [grid](../CollatzMarks/Across/Labels.lean) has 44,070 parent classes, each split by six further ternary digits into 729 classes. The [new count](../CollatzMarks/Fourth/Census.lean) uses that same grid.

| First target tick | New exclusions | Cumulative exclusions | Parents with any hit by then |
| --- | ---: | ---: | ---: |
| 0 | 786,567 | 786,567 | 21,659 |
| 1 | 1,184 | 787,751 | 22,103 |
| 2 | 0 | 787,751 | 22,103 |
| 3 | 94,488 | 882,239 | 23,340 |
| 4 | **648,630** | **1,530,869** | **33,663** |

There are **30,596,161** remaining out of 32,127,030. The largest hit count per parent is 607, attained at address 166,697. That leaves at least 122 choices per parent under this test. The [survival proof](../CollatzMarks/Fourth/Exit.lean) also retains at least one choice at every prescribed finite binary depth when intersected with the previous clock filters.

## Why the fourth tick is cheap to test

At tick three the target is z = (3n + 1)/4. The [next step](../CollatzMarks/Fourth/Peel.lean) has two cases.

- If z is even, z/2 has remainder 2 modulo 3. The visitor cannot enter by an odd step. An incoming halving already met at z. The only new visitor starts at z/2 itself, possible exactly at n ≡ 77 modulo 96. This class was already outside the grid.
- If z is odd, peel the last odd update from the visitor. With no trailing halvings this visitor already reached z. One trailing halving is impossible modulo 3. With more, peel a second odd update. The [four remaining tests](../CollatzMarks/Fourth/Entrances.lean) have inputs 2n+1, 32n+21, 128n+85 and 128n+99, with initial binary offsets 1, 5, 7 and 7. All use the existing inverse tree.

The [short proof](../CollatzMarks/Fourth/Short.lean) checks that the last three tests only see earlier successes. On this odd branch it suffices to keep the answer through tick one and check **one** additional inverse tree at 2n+1. This simplification holds independently of the population counts.

## When the reader knows less than the solver

Give a reader the checkpoint condition and n modulo 3¹³. Suppose the straight descent at 77 modulo 96 has been removed. This domain is broader than the 44,070 parents above. For each of the 531,441 possible readings, compare the two remaining cases n ≡ 1 or 5 modulo 8.

| At tick 3 | At tick 4 | Readings |
| --- | --- | ---: |
| Yes | Yes | 116,986 |
| No | No | 189,295 |
| No | Open | **4,011** |
| Open | Yes | **16,847** |
| Open | Open | 204,302 |

Each individual walk keeps a yes. A partial reading can become ambiguous when only one of two compatible starts acquires a visitor. [Lean counts the changes](../CollatzMarks/Fourth/Records.lean) using [the stored populations](../CollatzMarks/Fourth/Populations.lean). The example 6,381,905 and 63,777,533 has the same reading 4,613. Neither gets a visitor through tick three. Only the first gets one at tick four.

## Unresolved

A smaller visitor excludes a least failure without proving that the two trajectories reach 1. The remaining obligation in `coverage4` is to show that each fixed index eventually leaves the surviving set. No finite depth from these tests removes all indices. See also [which visitors survive a lift](PERSISTENT-VISITORS.md).
