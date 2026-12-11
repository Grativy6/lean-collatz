# How far away can a smaller companion be?

Write `N(q) = 17 + 384q`. Seven ordinary steps always reach the smaller number `5 + 108q`. To induct on the index in this one progression, it would suffice for every `N(q)` to reach 1 or to share an eventual orbit with some `N(r)` for `r < q`. The two orbits may visit their common point at different times. [Index descent and equivalence with Collatz](../CollatzMarks/Window.lean)

**No fixed search radius supplies that witness.** For every natural `T` and every lower index bound `B`, Lean constructs an index `q ≥ B` with all three properties below.

1. `N(q)` eventually reaches 1.
2. It avoids 1 at every ordinary step from 0 through `T`.
3. Its first `T+1` states are disjoint from the first `T+1` states of **every** smaller member of the progression.

This rules out a fixed bound on both search clocks, even for starts known to converge. It leaves room for a proof whose witnesses depend on the starting integer. [Exact theorem and ordinary-step proof](../CollatzMarks/Window.lean)

## Try it at 401

The only smaller member of the progression is 17. From 401, step 7 reaches 113. The two orbits still have no common state when both clocks stop at 14. Step 15 from 401 reaches **16**, which 17 visited at step 8. Step 19 from 401 reaches 1. The finite example and the unrestricted search-radius theorem have separate Lean declarations. [Checked example](../CollatzMarks/Window.lean)

## Why looking backwards also has a limit

Ten ordinary steps send `N(q)` to `4 + 81q`. Advancing both sides of a proposed meeting by those ten steps transports the same two search times to this new progression. [Ten-step formula](../CollatzMarks/Progression.lean)

On the new progression, choose a start `n` with two simultaneous congruences. Its successor `n+1` is divisible by `2^(T+1)`, and `n−4` is divisible by `81 · 3^(T+1)`. The Chinese remainder theorem makes those conditions compatible. The progression theorem lets us choose such a start, as far out as desired, in the component of 1.

For a particular index `q`, this yields a test before any search. If `2^(T+1)` divides `81q+5` and `3^(T+1)` divides `q`, a search to radius `T` in both orbits cannot find a smaller companion in the seventeen progression. This is a lower bound on the required search. An all-index argument that produces a sufficient search radius remains open.

The binary condition forces maximum growth throughout the forward shortcut window. Here a shortcut is one halving, with an odd update immediately beforehand if needed. A smaller start cannot catch this trajectory in an equal or shorter shortcut window.

For a longer path from a proposed smaller `p ≡ 4 (mod 81)`, align its last `i` shortcuts with the `i` shortcuts from `n`. If the aligned suffix from `p` has `s` odd updates, set `C = 3^(i−s)`. The state `a` just before that suffix satisfies

```text
C n ≤ a,        a + 1 ≤ C (n + 1).
```

For the earlier `d` shortcuts from `p`, put `L = 2^d` and let `G` be 3 raised to the number of odd updates. Splitting `p = L v + r` with `r < L` gives `a = G v + c` with `c < G`. The ternary condition supplies a multiple of 81, `w`, satisfying `G w = C (n−4)`. The lower bound on `a` forces `v ≥ w`. Subtracting `L w` from `p` therefore leaves a natural number `p′` still congruent to 4 modulo 81. In particular, `p′ ≥ 4`.

Using the upper bound on `a` in the earlier prefix gives `G (p′+1) ≤ 5 L C`. Hence `G ≤ L C`, which implies `L w ≥ n−4`. Putting the subtracted part back gives `p ≥ n`. This contradicts the proposed smaller companion. The ordinary-step proof synchronizes an even meeting state at its next halving. [Affine bounds, division and synchronization](../CollatzMarks/Window.lean)
