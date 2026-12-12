# The first missing pair

Let T halve an even input and send an odd input x to 3x + 1. A failure here means a positive start whose ordinary trajectory never visits 1.

**If k is the first failure, the first two consecutive failures are exactly 2k and 2k + 1.** They first meet at ordinary step 2r + 3, where r counts the factors of two in k + 1. Allowing separate clocks cannot make the maximum of the two times smaller. This is conditional on failure. The clock calculation also applies to many pairs that do reach 1.

[First pair](../CollatzMarks/IntervalMap/Pair.lean) · [Exact clocks](../CollatzMarks/IntervalMap/Clocks.lean) · [Test client](../checks/IntervalClient.lean)

## See the clock

```sh
python3 -B scripts/interval_map.py --pair 27
python3 -B scripts/interval_map.py --pair 135
```

| k | Pair | k + 1 | r | First common value | Ordinary time |
| ---: | --- | --- | ---: | ---: | ---: |
| 27 | 54, 55 | 4 × 7 | 2 | 94 | 7 |
| 135 | 270, 271 | 8 × 17 | 3 | 688 | 9 |

Both examples belong to the already verified interval. The two numbers share a destination at the indicated time. That fact alone says nothing about whether the destination ever reaches 1.

## Why the least pair is pinned down

1. If k were even or 1 modulo 4 it would drop to a smaller positive integer, apart from the known start 1. Thus k is 3 modulo 4. Write k + 1 = 2ʳu with u odd and r ≥ 2.
2. After 2r ordinary steps, k arrives at z = 3ʳu − 1. If z is 0 modulo 4, the earlier [row partner](../CollatzMarks/ExitBudget/Turn.lean) (3k − 1)/4 meets k, contradicting minimality. The remaining exit is **z = 2 modulo 4**.
3. At step 2r + 1 the left start 2k is at z. Two more steps give 3z/2 + 1. The right start 2k + 1 reaches 3z + 2 at step 2r + 2. One more halving gives the same value. [The turn proof](../CollatzMarks/IntervalMap/Turn.lean) computes the clock. [The two-clock proof](../CollatzMarks/IntervalMap/Clocks.lean) separates the earlier states using the powers of two and three during the two rises.
4. Every earlier pair with even member below 2k contains a success by halving. The only other pair starts at 2k − 1. In four steps that start reaches (3k − 1)/4, below k. This proves both directions of [first_minimum](../CollatzMarks/IntervalMap/Pair.lean).

The two members have the same fate, so it suffices to prove **one** of them reaches 1. The [fixed-gap criterion](PAIR-MAP.md) suggested looking at arbitrary windows. Here length two already exposes the actual single minimum.

## How many possible starts remain?

The following necessary tests concern the first failed **adjacent pair**. Earlier counts for least checkpoints or restricted partner searches have different denominators.

| Binary digits of k | Ternary digits of k | Reverse steps | Binary labels | Ternary labels | Upper bound on pair addresses | Period of the pair start |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 13 | 6 | 9 | 297 | 394 | 117,018 | 11,943,936 |
| 18 | 7 | 11 | 6,110 | 1,174 | 7,173,140 | 1,146,617,856 |

A shortcut counts a halving and includes the immediately preceding odd operation when needed. The reverse column counts inverse shortcuts.

- [Binary scan](../CollatzMarks/IntervalMap/Bits.lean). On the residue r modulo 2ᵇ, evaluating b shortcuts on 2ᵇq + r gives a line 3ᵃq + e. Discard a line when its slope is smaller and it is already below the start at q = ⌊4,478,976 / 2ᵇ⌋. As soon as the low bits reveal the turn after the initial rise, discard the wrong turn.
- [Ternary scan](../CollatzMarks/IntervalMap/Trits.lean). A backward step can double a state y. If y is 2 modulo 3 it can also go to (2y − 1)/3. Each latter move consumes a trit. Prune if the accumulated power of three beats the accumulated cost in powers of two. Such a path supplies a smaller positive ancestor.
- [Combination](../CollatzMarks/IntervalMap/Gate.lean). The pair start is even. Its half determines the two residue labels. They identify at most one pair address per period. The larger screen leaves at most **0.626%** of the full period. Membership certifies only that these tests did not reject the address.

The [larger client](../checks/WindowCensus.lean) proves that unrestricted Collatz is equivalent to finding a successful member of each remaining pair above 8,957,952. The portable [Python reader](../scripts/interval_map.py) checks the counts independently with a flat binary scan and a forward enumeration of the words excluded by the reverse test.

## What can a smaller window tell us?

Take the 17 offsets 27 through 43. For a parameter q, add Aq to these offsets and Bq to a second row of 17 positions, where 0 < B < A. If every position in the second row meets **some** position in the first, any success in that second row transfers back to the first. A sender may serve more than one target.

The price is the lowest ordinary clock cap that works for every multiple of some positive stride in q. Both clocks and the choice of sender may vary. The slide comparison allows the second row to start at any integer from 1 to 26.

| Freedom | Exact price | Witness |
| --- | ---: | --- |
| Same 17 offsets, any shrinking scale | 112 | A = 4, B = 3 |
| Slide the second row at 4 to 3 | 24 | Start at 10 |
| Slide and choose the scale | 18 | A = 3, B = 2, start at 10, 11, 12, 13 or 14 |

For the last line the sender clock can be 16 and the target clock 18. Only that ratio and those five starts achieve the optimum. At A = 3 and B = 2, **all multiples of m work exactly when 4,096 divides m**. In particular, for each nonnegative t, a success in the row beginning at 8,192t + 10 transfers to the row beginning at 12,288t + 27.

```sh
python3 -B scripts/interval_map.py --prices
```

The [transfer test](../CollatzMarks/IntervalMap/Transfer.lean) uses a sufficiently large perturbation to recover the base endpoints and the two linear rates. When both rows use the same offsets and at least one offset converges, [the charge argument](../CollatzMarks/IntervalMap/Shape.lean) forces A/B to be a positive power of 4/3. A [strictly decreasing weight](../CollatzMarks/IntervalMap/Weight.lean) then forbids a transfer before the slowest offset enters the loop and pays the extra clock difference.

[The clock difference](../CollatzMarks/IntervalMap/Rate.lean) is fixed across all matches at the same scale. [Extending both clocks](../CollatzMarks/IntervalMap/Deadline.lean) to the boundary of their square turns the apparently infinite optimization into a [finite comparison](../CollatzMarks/IntervalMap/Table.lean). [Prices](../CollatzMarks/IntervalMap/Price.lean) · [Exact stride](../CollatzMarks/IntervalMap/Stride.lean)

## A retained class that defeats every fixed time budget

Pick any finite binary depth b, ternary depth d, reverse fuel and ordinary search horizon H. Consider k with **k + 1 divisible by 2ᵇ** and **k divisible by 3ᵈ**. [DelayedMinimum](../checks/DelayedMinimum.lean) shows that one can choose arbitrarily large such k in **each positive orbit component** with all the following properties.

- The address of 2k passes both tests.
- No positive p below k meets k using any pair of ordinary clocks from 0 through H.
- The adjacent pair 2k, 2k + 1 has an exact turn with r = H + b + 2.

The rise realizes the greatest possible shortcut growth during the forward window. When the other route is longer, pull its extra prefix back to the ternary residue zero. That leaves a nonnegative intercept even with no restriction on the smaller partner's residue. Comparing the two resulting linear terms forces p ≥ k. The proof uses the estimates from [Window](../CollatzMarks/Window.lean).

**A concrete example.** Put k = 122,908,086,084,743,301,431,295. At depths 18 and 7 with reverse fuel 11, its doubled address passes. No smaller partner meets k with both clocks at most 17. The two consecutive starts first meet at step 77 and first reach 1 at step 551. The original k first reaches 1 at step 550. [The four checks](../checks/DelayedMinimum.lean) use the ordinary function.

The constructed k depends on the horizon. This does not produce a single input avoiding all smaller partners forever. Even on this one class, proving a success for each remaining pair would prove unrestricted Collatz.

## Replay

```sh
python3 -B scripts/verify.py
lake env lean -DwarningAsError=true checks/WindowCensus.lean
lake env lean -DwarningAsError=true checks/DelayedMinimum.lean
```

The ordinary driver includes the smaller kernel count and both independent Python counts. The second command checks the larger count in Lean separately. The third checks the time obstruction and the concrete example.

## Unresolved

The finite tests do not cover every first-pair address. The [family theorem](../CollatzMarks/IntervalMap/Family.lean) shows that even prescribing a single exact rise length and any finite set of low ternary digits still permits representatives in every positive orbit component. To finish, we need a return argument for a supplied surviving pair. Choosing a different representative with the same timing would leave that obligation open.
