# Following the seven-step drop

Let `N(q) = 17 + 384q`. After seven ordinary Collatz steps it reaches `5 + 108q`. Three more steps reach `4 + 81q`. We would like an actual meeting with the orbit of some `N(r)` with `r < q`. Showing that each positive index eventually supplies such a meeting or reaches 1 would prove unrestricted Collatz. [Induction on the index](../CollatzMarks/Window.lean) · [Ordinary-step identities](../CollatzMarks/Progression.lean)

## Read a smaller index

Suppose the original orbit visits `y` after the drop. Double `y` until it first reads **4 modulo 81**, calling the number of doublings `e`. The values on this orbit are prime to three. For each of the 54 such residues, Lean checks that exactly one exponent between 0 and 53 works. Set

```text
r = (2^e · y − 4) / 81.
```

If `r < q`, there is a witness. The smaller start `N(r)` takes ten steps to `2^e · y` and exactly `e` further halvings to `y`. If the comparison fails, this particular state supplies no smaller index by pure doubling. A later state or a different route may still work. `smallerIndex?` implements the comparison. [Reader, minimality and both clocks](../CollatzMarks/Handoff.lean)

At index **8** the drop is **869**. Its next six states are **2,608, 1,304, 652, 326, 163, 490**. Since `490 = 4 + 81·6`, the ten-step endpoint for index **6** is already in view. The same identity works for every positive `t`: the dropped start at index `8t` meets the smaller index `6t`. [Uniform eight-to-six handoff](../CollatzMarks/HandoffMarks.lean)

The mechanism also works beyond the checked interval. At index **43,659**, the drop is **4,715,177**. At step 111 from there it reaches **24,280**. Four doublings give **388,480**, so the smaller index is **4,796**. Its start **1,841,681** reaches 24,280 at step 14 and lies in the verified interval. This gives the start **16,765,073** a complete convergence witness. [Checked calculation](../CollatzMarks/HandoffBudget.lean)

## Which marks matter?

Write `4 + 81q = 2^a u` with `u` odd and greater than one. Let `k` be the next exact mark, so `3u+1 = 2^k v`. The first-mark decision depends only on **a and k**. Lean computes the phase of `v` from an 18-entry table and `k`. The next aligned value is smaller exactly when `a+k ≥ e+2`. The strict comparison follows from `3u < 3u+1 < 4u`. [First-mark decision](../CollatzMarks/Handoff.lean)

Farther along, the last **four** exact marks suffice to recover the phase of the current odd value. In the affine formula for four odd updates the starting value has coefficient `3^4 = 81`, so it drops out modulo 81. Three marks can give different readings on a single actual orbit. At index 2 the triple `[1,1,2]` leads once to 121 with phase 30, and later to 175 with phase 48. The magnitude still matters when comparing the resulting index with the start. [Four-mark formula and three-mark counterexample](../CollatzMarks/HandoffMarks.lean)

## Use the floor already proved

Take `b = 4,478,977`, one above the existing certificate. Consider a prefix with `m` odd updates and `K` recorded halvings from the odd start `u`. If it enters the verified interval, we already have its finish. As long as every odd state `s` stays above the interval, `(3s+1)/s ≤ (3b+1)/b`. Multiplication over the prefix bounds its growth. For endpoint phase `e`, a smaller companion or a finish inside the checked interval is guaranteed whenever

```text
2^e · (3b+1)^m < b^m · 2^(K+a).
```

The conclusion gives either an actual visit inside the protected interval during the prefix or a smaller companion. Conversely, a convergent orbit eventually repeats the two-cut at 1, so sufficiently many marks on that tail pay any finite deficit. Lean proves that the existence of a paid prefix at **every** positive index is equivalent to unrestricted Collatz. That all-index assertion remains open. The finite interval still ends at 4,478,976. [Exact product bound and equivalence](../CollatzMarks/HandoffBudget.lean) · [Related earlier floor-product estimates](https://github.com/Chessing234/collatz/blob/5907d2342ae461b0dbc605a4fb72bae3e29343da/Collatz/Exploration/FloorProductError.lean)

## The remaining homes

The period stays **4,478,976**. The previous proofs left **44,697** candidate residues for the least failing five-modulo-twelve checkpoint. This refinement temporarily splits a progression's index. A parent is crossed out only after every child has a checked path to a smaller checkpoint. **32 parent proofs with 67 child routes remove 623 original addresses, leaving 44,074.** [Parent witnesses and kernel count](../CollatzMarks/SplitCover.lean)

One parent, `2105 + 6144t`, removes 566 of the old addresses. When `t = 2k` its orbit joins the smaller checkpoint `221 + 1296k`. When `t = 2k+1` it joins `3917 + 5832k`. Both companions are 5 modulo 12. The two cases exhaust all natural `t`.

**236,201 modulo 4,478,976** is a specific surviving address. For *every* finite radius there are arbitrarily large starts in that address that avoid 1 and have no meeting inside both search clocks with **any** smaller five-modulo-twelve checkpoint. The same starts later have a certified handoff to a smaller positive seventeen index. They can be chosen in the component of 1. Thus a table of fixed-radius meeting searches alone cannot remove this address. [Late handoffs and the exact quantifiers](../CollatzMarks/LateHandoff.lean)

The constructive proof uses a run of one-cuts followed by a long halving block. After at least three one-cuts, exactly positions **26 modulo 54** in that halving block return to four modulo 81. If the block reaches its 26th halving, that value is below the start of the run for 3 through 41 one-cuts and above it for 42 or more. Longer runs can be paid at a later eligible position. There is no proof that each orbit produces a large enough payment. Even with the initial valuations fixed at ten and seven, nine one-cuts followed by a two-cut can leave this reader waiting for arbitrarily many further steps. [Phase and sharp sign change](../CollatzMarks/HandoffRuns.lean) · [Fixed-exit examples](../CollatzMarks/LateHandoff.lean)

## Replay

Run `python3 scripts/verify.py --fetch-cache` for the Lean certificates. Run `python3 scripts/check_handoffs.py` to independently replay every split child, count a full period and survey ordinary orbits in the original verified interval. Add `--rediscover` to repeat the route search. It tests temporary refinements of sizes 1, 2, 3, 4, 6 and 12. On the 11,663 positive indices with `N(q) ≤ 4,478,976`, the reader first reported a positive smaller index in **10,929** cases and index zero in **734**. The longest wait for a positive first report in that sample was 350 steps from the drop, at index 8,699. [Replay script](../scripts/check_handoffs.py)
