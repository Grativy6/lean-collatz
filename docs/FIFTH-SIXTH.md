# Fifteen readings and one

Keep the [fourth tick](FOURTH-TICK.md) convention. A checkpoint starts at 5 modulo 12. A smaller checkpoint can arrive at the same number on its own clock. By the time they meet, it may have made at most twelve more odd moves than the target. An odd update and the halving after it take separate ticks.

| Original | First target tick | A smaller visitor | Visitor tick | Meeting value |
| ---: | ---: | ---: | ---: | ---: |
| 4,742,141 | 5 | 4,678,313 | 36 | 5,334,910 |
| 14,949,545 | 6 | 14,748,329 | 37 | 50,454,718 |

Only the target clock is minimized. [Check the witnesses](../checks/FifthClient.lean) or run the ordinary inverse search.

```sh
python3 -B scripts/six_step.py --target 14949545
python3 -B scripts/six_step.py --check
lake build CollatzMarks.Fifth.Earlier
lake env lean -DwarningAsError=true checks/FifthClient.lean
```

## Exactly when a visitor first appears

Write n = 5 + 12q. The [fifth tick](../CollatzMarks/Fifth/Read.lean) is first exactly when **n is 29 modulo 32** and q modulo 531,441 belongs to [these fifteen codes](../CollatzMarks/Fifth/Difference.lean). This statement covers every checkpoint.

For the sixth tick, use the three binary cases from the earlier sieve. In addition to the checkpoint condition, require n to be 1 modulo 8, 125 modulo 128 or 2,037 modulo 2,048. Within that domain the first meeting is at six exactly when

    n = 14,949,545 + 25,509,168 k,    k ≥ 0.

The entire progression meets the binary condition. Leaving that condition out would be wrong. The checkpoint 29 is outside it and reaches the smaller checkpoint 17 at tick six. The [client](../checks/FifthClient.lean) verifies both the progression and the exception.

## What the grid lost

Each of the 44,070 live parent addresses has 729 ternary refinements. A code selects the six low trits of the quotient for the parent column and six more trits for the refinement.

| Through tick | Fresh exclusions | Refined classes still open |
| --- | ---: | ---: |
| 4 | 648,630 | 30,596,161 |
| 5 | 135 | 30,596,026 |
| 6 | 56 | **30,595,970** |

The fifth tick selects 15 quotient codes and nine surviving binary rows per code. That changes 54 distinct parents. The sixth selects a single quotient code, 182,913, in 56 surviving rows. [Lean computes the disjoint counts](../CollatzMarks/Fifth/Count.lean) using a [small list of possible additions](../CollatzMarks/Fifth/SmallGrid.lean). All affected parents already had a hit by four. The number of parents touched remains 33,663. The [largest exclusion count](../CollatzMarks/Fifth/Parents.lean) is still 607 out of 729 at address 166,697.

## How the rule was found

1. [Follow the two target steps](../CollatzMarks/Fifth/Cuts.lean). On the grid, only 125 modulo 128 can gain at five. Only 9 modulo 16 can gain at six. A halving often carries back to an earlier meeting. A potential odd predecessor that is a multiple of three is unreachable from any checkpoint.
2. On the other branches, [peel off the last odd step](../CollatzMarks/Fifth/Back.lean). The visitor can follow it with any number of halvings. Zero gives the old answer. One or two are impossible in these branches. Each further step has to meet the exact odd cost.
3. The next comparison sits just above the interval used at tick four. [A gap between powers](../CollatzMarks/Fifth/Offset.lean) buys an additional half unit. Through twelve odd steps, whenever 2ˢ is below 3ʰ it is at most 74/75 of 3ʰ. That gap lets the existing inverse tree decide the comparison from n ≥ 37. The proof checks 29 separately.
4. Undo [two odd updates](../CollatzMarks/Fifth/Two.lean) at tick five or [three](../CollatzMarks/Fifth/Three.lean) at six. Subtract the old tree as the new tree is traversed. [The resulting lists](../CollatzMarks/Fifth/Codes.lean) are kernel checked.

## One more bit and the reason it can matter

On the live grid, the exact set of ordinary moduli m that decide every **by-deadline** question is given by divisibility. At four, m must be a multiple of 8 · 3¹³. At both five and six, it must be a multiple of 16 · 3¹³. [Necessity and sufficiency](../CollatzMarks/Fifth/Sharp.lean) apply even to moduli with other prime factors.

One reading behaves differently when the sender also attests to earlier filtering. The starts 4,742,141 and 476,661,749 agree modulo 8 and modulo 3¹³. The first gets a visitor at five. The second first gets one at seven. It belongs to the 70,709 modulo 139,968 family in [the old route list](../CollatzMarks/RouteData.lean). The [ordinary replay](../CollatzMarks/Fifth/Earlier.lean) traces that exclusion to a smaller visitor at clock 22. Thus only the first answer survives on the earlier live grid for this reading.

## Unresolved

The [coverage theorem](../CollatzMarks/Fifth/Exit.lean) still requires an exit for each fixed index. Each parent retains at least one choice at every finite depth, even with the earlier clock and price filters. The new exclusions leave the ordinary Collatz conjecture open.
