# Which visitor meets the target?

[Run the comparison](../scripts/neighbor.py) · [Lean client](../checks/NeighborClient.lean) · [What remains](../CollatzMarks/Neighbor/Exit.lean)

A checkpoint is a positive integer congruent to 5 modulo 12. Two starts meet when their ordinary Collatz paths reach the same number, possibly after different numbers of steps. A least failing checkpoint cannot meet a smaller checkpoint. Otherwise it would inherit the smaller one's path to 1.

## An example beyond the old deadline

At **231,413**, the smaller visitors are **28,925** and **115,709**. The second one reaches **370,696** in 19 steps. The target reaches it in 20. Each path uses eight odd updates.

```sh
python3 -B scripts/neighbor.py --target 231413
python3 -B scripts/neighbor.py --check
lake build CollatzMarks.Neighbor.Final
lake env lean -DwarningAsError=true checks/NeighborClient.lean
```

For **every** n = 231413 + 4478976t, one of the same two formulas supplies a visitor at zero extra odd updates. This includes all thirteen indices still open after the [seven-step test](SEVENTH.md). For t = 61 + 6561k, no visitor fits through step seven even with fourteen extra odd updates. [The same progression passes when the target clock can vary](../CollatzMarks/Neighbor/Final.lean).

## Why two visitors suffice

Take n = 53 + 192q. After one odd update and five halvings the target is at x = 5 + 18q. Split x + 1 as 2ʳu with u odd. The integer r records the length of the climb. Put C = 3ʳu. This is odd, so exactly one of the following two equalities holds at the specified clocks.

| C modulo 4 | Smaller checkpoint p | Its location after four steps | Target steps | Visitor steps |
| ---: | --- | --- | ---: | ---: |
| 1 | (n − 13)/8 | floor(x/2) | 2r + 7 | 2r + 4 |
| 3 | (n + 5)/2 | 2x + 1 | 2r + 8 | 2r + 7 |

After the climb the target has reached C − 1. Divisibility by four determines which clock pair lines up. Both choices preserve the odd-update count when they win. [Entrance](../CollatzMarks/Neighbor/Switch.lean) · [Phase calculation](../CollatzMarks/Neighbor/Phase.lean) · [Clocks](../CollatzMarks/Neighbor/Clocks.lean). These are sufficient clocks. The other visitor can still meet at different times.

There is also a separate argument for the other half of the 53 modulo 96 family. For each positive x some checkpoint p meets it with p + 1 ≤ 8(x + 1). For n congruent to 149 modulo 192 apply this at x = (3n + 1)/64. This gives p < n. The [factor-eight bound](../CollatzMarks/Neighbor/Floor.lean) concerns meetings. A direct ancestor of x would need to visit x itself. Among the previously possible first marks 2, 3 and 5 for a least failing checkpoint, only 2 and 3 remain.

## When the choice is hidden

At 231,413 + 4,478,976t, write t = s + 6561k. Even knowing s, the exact climb length r and the start modulo a fixed positive m can leave both choices possible. [Turn.ambiguity](../CollatzMarks/Neighbor/Turn.lean) gives a pair for every s, m and arbitrarily large r. In the following example both starts have s = 61, rise 10 and remainder 32,757 modulo 65,536.

| Start | Visitor | Steps, target and visitor | Meeting |
| ---: | ---: | ---: | ---: |
| 273,448,949 | 136,724,477 | 28 and 27 | 2,217,437,572 |
| 940,643,418,101 | 117,580,427,261 | 27 and 24 | 2,542,604,974,186 |

## Counting whole classes

The same choice works on a larger grid. Each of [32 more plans](../CollatzMarks/Neighbor/Plans.lean) contains a forward stem and two reverse paths to checkpoints. F takes a shortcut step, E doubles and O takes the integral odd predecessor (2y − 1)/3. The [validator](../CollatzMarks/Neighbor/Route.lean) proves the two paths give smaller checkpoints on the entire declared progression. The zero-extra-price statement above is specific to 53 modulo 192.

| Step | Whole parents still represented | Refinements left |
| --- | ---: | ---: |
| Seven steps at price twelve | 44,070 | 30,588,173 |
| Additional price-fourteen test at 231,413 | 44,070 | 30,588,172 |
| Combined meeting proof | **42,636** | **29,600,332** |

The first family removes 268 live parents and the additional plans remove 1,166 more. [Row count](../CollatzMarks/Neighbor/Census.lean) · [Combined count](../CollatzMarks/Neighbor/Totals.lean) · [Overlap](../CollatzMarks/Neighbor/Final.lean). The total decrease of 987,841 from the uniform test includes one refinement already settled separately. The net gain over the previous result is **987,840**.

The unrestricted conjecture remains open. [Neighbor.coverage](../CollatzMarks/Neighbor/Exit.lean) gives the exact remaining condition. Every fixed index must eventually leave the combined test. At each fixed depth every remaining parent still has a surviving index. The surviving index can depend on the depth.
