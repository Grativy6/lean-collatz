# Nothing yet, or never?

Two starts give the same answer at depths zero, one and two. Neither has a cheaper offer in those first checks. At depth three they part company.

| Original start | Through two earlier swaps | At three | What settles it |
| ---: | --- | --- | --- |
| 69,359,963,239 | No saving yet | 54,065,306,623 | The smaller number runs straight into the original in 41 ordinary steps. |
| 7,498,855 | Already ruled out by the endpoint test | Still no saving | The inverse tree ends. No further swap in these six families can help. |

Both originals reach 1, by steps 393 and 279 respectively. They have the same low twelve binary digits and the same low seven ternary digits. [The small Lean client](../checks/ThirdClock.lean) recomputes the numbers. The question is whether the [six swap families](SIX-FAMILIES.md) will ever give a smaller offer. Other ways to prove convergence remain available.

## Try the reader

Run from the checkout with Python 3.

```sh
python3 -B scripts/earlier_clock.py --compare
python3 -B scripts/earlier_clock.py 69359963239 --depth 2
python3 -B scripts/earlier_clock.py 69359963239 --depth 3
python3 -B scripts/earlier_clock.py --make 17 --power 3 --compare
python3 -B scripts/earlier_clock.py --check
```

[The new reader](../scripts/earlier_clock.py) uses the [full inverse](../scripts/grouped_clock.py) on any remaining suffix. The comparison option also enumerates from the beginning. Each improvement is replayed with the ordinary Collatz rule T. The cost in ordinary steps has its own field. A depth counts swaps.

## What an improvement proves

At each depth the reader retains the smallest positive number prime to three offered by any compatible history up to that depth. At an admitted original left exit q, the depth-zero price is the original start n. [One earlier swap](TWO-SWAP-PRICE.md) cannot lower it after the ternary screen. The first possible improvement is at depth two.

[The direct ancestor result](../CollatzMarks/APath/Direct.lean) applies at every finite depth under the specified source and residue hypotheses. If the price ever drops to x, then Tᵗ(x) = n for some t. To see why, remove the final swap. It is A or D on this domain. There was at least one earlier swap, so the earlier segment has enough ordinary time to absorb the price's initial grouped step. Its endpoint is the right member just before the final swap. This number reaches n in one ordinary step for A, seven for D.

When 128x ≤ 3n, [the one-odd parent lemma](../CollatzMarks/OneOdd.lean) supplies a checkpoint p below n with remainder 5 modulo 12. Its path takes at most eight more ordinary steps than the path from x. The improvement is a direct exclusion of n as the least failing unit. It makes no assertion about winning an unrestricted search for every n.

## The delay is unbounded

Choose any first improvement depth D ≥ 2, any finite screening depth d, any lower bound B, and any nonnegative integer c. There is an original n above B which passes the combined screen through d and **does reach 1**. Its price stays n through every search depth below D. At depth D it falls to x with 5ᶜ(x + 1) < n. The gain can be made large enough to supply the smaller checkpoint, regardless of D.

This is [APath.any_depth](../CollatzMarks/APath/Existence.lean) and [APath.any_checkpoint](../CollatzMarks/APath/Certificate.lean). The start can depend on all four choices. The proof uses a convergent lift in an arithmetic progression. The command-line generator exhibits the price boundary and replays its witness. The existence theorem alone does not give convergence for every generated number.

## How to skip a forced run

For the indicated sources with n ≡ 7 modulo 8 and n ≡ 37 modulo 81, the only incoming family is A. Reversing it changes the parameter to (2n − 2)/3. The next decoded source is

$$n' = (128n-11)/27.$$

No orientation of this step improves the original price. The identity

$$27(101n'-11)=128(101n-11)$$

lets us skip several forced steps in a single calculation. Let v count how many times 3 divides 101n − 11. Then k = max(0, floor((v − 1)/3)) steps of this kind can be skipped. After k steps, the transformed quantity 101n − 11 has been multiplied by 128ᵏ and divided by 27ᵏ. The right and left roles switch with each step. The final answer compares the remaining search price to the original n.

[Forced choices](../CollatzMarks/APath/Forced.lean) · [Splitting the search](../CollatzMarks/APath/Skip.lean) · [Exact length and result](../CollatzMarks/APath/Length.lean). These formulas are applied only on their stated domain.

## Building the two continuations

One can prescribe the far end by a congruence on the original n. A high power of three on the selected side pays for the growth during the forced part. The multiplier inequality rests on 3⁴ = 81 > 80 = 5 · 2⁴. This leaves room for a later gain even if the decoded source has grown by a factor of five at every earlier step.

[Congruence](../CollatzMarks/APath/Prescribe.lean) · [Size estimate](../CollatzMarks/APath/Drop.lean) · [First saving](../CollatzMarks/APath/FirstGain.lean).

Instead, the terminal source can be chosen 7 modulo 9. Here only A is available, it cannot improve the current bound, and the resulting parameter has no predecessor. [Closed case](../CollatzMarks/APath/Closed.lean).

For any fixed low binary and ternary windows the two continuations can start at numbers with those windows identical. The [paired examples](../CollatzMarks/APath/Paired.lean) can be chosen convergent, arbitrarily large and indistinguishable by arbitrarily many initial **improvement flags**. Sharing the exact prices would disclose the originals at depth zero. The [controls](../CollatzMarks/APath/Controls.lean) distinguish the endpoint certificate from the bounded history.

## Interpreting a result

* **Improved** supplies the smaller ancestor and a verified ordinary clock.
* **Ruled out** means the end test or an empty next level certifies that no deeper search in this family can lower the price.
* **Open** means no strict improvement through the requested budget and no negative certificate from these tests.
* **Outside** is used by the Python front end when the source or residue hypotheses are missing.

[The verdict theorem](../CollatzMarks/APath/Frontier.lean) proves the first three interpretations for the Lean implementation. The Python program is a separate implementation tested against direct enumeration.

## Unresolved

[APath.terminal](../CollatzMarks/APath/Paired.lean) leaves the ordinary implication on retained q that never gain. If 3q + 2 reaches one, must 18q + 13 reach one? The individual examples above settle neither that universal statement nor unrestricted Collatz. [Pinned comparison](../checks/AgainstUpstream.lean).

Hearthline for Chris Pang, 12 December 2026. Built on the price reader, the six swap families and the earlier one-odd checkpoint comparison.
