# A smaller partner before the first drop

A start k can join the path of a smaller positive number p while both are still high above k. Once p is known to reach 1, that meeting is enough.

**The lead can be any prescribed nonnegative number of ordinary steps.** The [separate exact-lead proof](../checks/ExactLead.lean) constructs arbitrarily large examples. Here is one with a lead of eight.

| Ordinary steps | What happens |
| ---: | --- |
| 9 | The adjacent pair 2k and 2k + 1 first meets. |
| 34 | k reaches 6,783,775,489,910,795,008. The smaller p reaches the same state in 26 steps. |
| 42 | k first falls below its own start, to 26,499,123,007,464,043. |
| 350 | k first reaches 1. |

Here **k = 41,311,533,160,148,839** and **p = 34,856,606,103,875,583**. The first line concerns two different starts from the next three lines. No p below k can reach a state on k's first 33 steps within 42 steps of its own. At step 34, p is the sole smaller sender in that budget. It is divisible by three, so restricting the search to 5 modulo 12 would miss it.

[Concrete Lean checks](../checks/AfterTurnClient.lean) · [Python reader](../scripts/after_turn.py)

```sh
python3 -B scripts/after_turn.py --demo
python3 -B scripts/after_turn.py --v 1290985411254651 --depth 12 --cap 26
```

## What “any lead” means

Let H be the least clock bound for which some p < k meets k with both paths using at most H ordinary steps. Let D be the first time the trajectory of k drops below k. A direct drop is itself a meeting, so H ≤ D.

For each L ≥ 0 there is an H such that **D = H + L** occurs arbitrarily far out, in every positive orbit component. After H is chosen the other path can be given any finite budget J ≥ H. An example can still be selected with no smaller partner on the first H − 1 steps of k, even with that larger J. The example can depend on J. See [all_leads and square](../checks/ExactLead.lean).

For L ≥ 3 choose d ≥ 3 with

```text
32 · 2ᵈ · 2ᴸ ≤ 81 · 3ᵈ < 32 · 2ᵈ · 2ᴸ⁺¹.
```

One or two further multiplications by 3/2 reach the next factor-of-two band. Choose the high digits so the peak permits L + 1 halvings. The first halving gives the smaller partner and the last one gives the drop. The same construction at d = 1 or 2 uses a one-step sender. For L = 0 a different initial segment drops immediately after its protected prefix.

## A later exit rules out an entire residue

Suppose k is the least failing positive integer. For any odd x in its orbit component, follow the initial run of odd shortcuts. A shortcut performs one halving and includes the preceding odd update when necessary. If the first even input is divisible by four, two even inputs follow the odd run. Call this a double exit.

The start (x − 1)/2 then meets x. Consequently **every such x is at least 2k + 1**. Equality is attained at the second member of the first failed pair. [The proof](../CollatzMarks/AfterTurn/Near.lean) uses the actual ordinary trajectories.

The [binary scan](../CollatzMarks/AfterTurn/Scan.lean) checks this condition at later odd states as well as at the start. It rejects a residue only when the observed bits already certify the double exit and the affine upper bound holds for every high part. The [ternary test](../CollatzMarks/IntervalMap/Trits.lean) is unchanged.

| Low bits of k | Low trits of k | Previous binary labels | Now | Pair addresses at most | Period of 2k |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 13 | 6 | 297 | 254 | 100,076 | 11,943,936 |
| 18 | 7 | 6,110 | 5,075 | 5,958,050 | 1,146,617,856 |

On the larger grid the upper bound drops by 1,215,090, leaving at most **0.520%** of the full period. This counts necessary labels of the first failed adjacent pair. A retained label need never produce a failure. [Previous grid](INTERVAL-MAP.md) · [Current reduction](../CollatzMarks/AfterTurn/Cells.lean) · [Large kernel computation](../checks/LaterCensus.lean)

## Why the price is exact

Write k = 32v + 7. The adjacent pair first meets at nine. At its own step nine, k is at w = 81v + 20. Put p = 27v + 6. Then w + 1 = 3(p + 1). Assume 2ᵈ divides w + 1 with d ≥ 3. After d odd shortcuts let Y be the peak reached from w. Its value plus one is 3ᵈ(w + 1)/2ᵈ.

- If Y is divisible by four, k and p meet at 10 + 2d and 2d + 2. [This positive identity](../CollatzMarks/AfterTurn/Branches.lean) needs no trit test.
- Suppose 3 raised to ⌊(J + 1)/2⌋ divides v. A smaller partner within the rectangle of 10 + 2d steps on k and J steps on the other side exists exactly when Y is divisible by four and J ≥ 2d + 2. The first clock must use its entire allowance, and p is the only possible sender. [Exact price and exclusion of all units](../CollatzMarks/AfterTurn/Price.lean)

The [prefix comparison](../CollatzMarks/AfterTurn/Prefix.lean) removes a shared multiple from an incoming path. The remainder is a nonnegative path from a small start. The [finite test](../CollatzMarks/AfterTurn/Finite.lean) proves when that path cannot beat the original. The endpoint alone is insufficient. For example, the base 27 encounters the relevant interval again at shortcut 31, but the 22 odd updates there give the wrong rate to improve it.

[Counting actual odd operations](../CollatzMarks/AfterTurn/Rectangle.lean) makes the trit requirement independent of the second rise length. [Growth at the last clock](../CollatzMarks/AfterTurn/Height.lean) fixes the minimum price. [The two possible turns](../CollatzMarks/AfterTurn/Realize.lean) can be selected in any positive component.

## Replay

```sh
python3 -B scripts/verify.py
lake env lean -DwarningAsError=true checks/LaterCensus.lean
lake env lean -DwarningAsError=true checks/ExactLead.lean
```

The main driver includes the smaller kernel count, the example client and the Python controls. The larger count and the construction for arbitrary leads run separately.

## Unresolved

The single first-pair residue **602,562,254 modulo 1,146,617,856** survives the larger screen. Even after fixing the initial pair's first meeting at nine, this address can miss every smaller partner in any prescribed finite rectangle, arbitrarily far out in every positive component. [The address proof](../CollatzMarks/AfterTurn/Address.lean) and [its membership check](../checks/LaterCensus.lean) leave the unrestricted problem open. A construction that chooses favourable high digits cannot replace a return argument for the supplied input.
