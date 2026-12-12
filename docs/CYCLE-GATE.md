# How short could a loop be?

A shortcut halves an even input. At an odd input it performs `3x+1` and the first halving together. Count p shortcuts and s odd updates on a path that returns to its start. The ordinary clock uses p + s steps.

**From the verified interval through 4,478,976**, Lean proves that a positive return starting above 2 on the shortcut map needs at least **15,241 shortcuts**, including at least **9,616 odd updates**. On the ordinary map a return starting above 4 needs at least **24,857 ordinary steps**. These bounds also apply to a repeated traversal of a shorter period. [Cycle proof](../CollatzMarks/Cycle.lean) · [Ordinary clock](../CollatzMarks/OrdinaryPeriod.lean)

A path might never repeat. Bounding the lengths of loops leaves that possibility open.

## The larger number in the benchmark

The [pinned reference](https://github.com/google-deepmind/formal-conjectures/blob/257e56652a37ca1bc24f201bb6eb248e558ab8c3/FormalConjectures/Wikipedia/CollatzConjecture.lean#L94-L105) asks for at least 217,976,794,617 shortcut steps. Its local declaration has an admitted proof. Our [comparison client](../checks/AgainstUpstream.lean) uses its type and tests the following distinct implications.

| Input to the proof | Conclusion |
| --- | --- |
| This project's own finite certificate | p ≥ 15,241 and s ≥ 9,616 |
| Convergence through 2^71 as an explicit premise | If p < 217,976,794,617, the only possible pair is p = 114,208,327,604 and s = 72,057,431,991. At least 13,012,221,340 local minima are required. |
| Convergence through 2^71 plus a drop for each candidate in the finite set below | p ≥ 217,976,794,617 |
| Convergence through 2^72 as a stronger alternative premise | p ≥ 217,976,794,617 and s ≥ 137,528,045,312 |

Bařina’s [verification project](https://pcbarina.fit.vutbr.cz/) reports the external 71-bit computation. This checkout has no kernel proof of that whole interval. Hercher’s [paper, especially Theorem 27 and Corollary 29](https://arxiv.org/abs/2201.00406), describes prior sharper cycle estimates and a computational argument. The present bounds record what this local proof can replay. They are not a claim of a new best bound or a gap in that literature.

## What the checker does

1. **Cover starts by parity.** Each node represents two arithmetic progressions with the same parameter, one for the start and one for its current value. Splitting the parameter into odd and even covers all children. The checker discards only terms already forced down to the floor. It accepts a leaf when both the intercept and slope satisfy the desired growth inequality.
2. **Join short blocks.** Above the checked floor F, some positive block of at most 22 shortcuts has growth bounded by `(3 + 17/(25F))^s / 2^p`. The tree has 290 leaves. A partially completed last block costs one fixed factor. Repeating an entire cycle removes that factor. [Block checker](../CollatzMarks/BlockCover.lean)
3. **Compare powers.** A return requires `3^s < 2^p ≤ (3 + 17/(25F))^s`. The rational neighbours 1,054/665 and 14,187/8,951 bound p/s strictly. Their cross-products differ by one, so p and s are at least the sums of their respective numerators and denominators.
4. **Keep the rounding visible.** The [integer checker](../CollatzMarks/PowerCheck.lean) squares a lower and upper bound, rounds outward, and checks that the input bits reconstruct the requested exponents. It handles the much larger comparisons without evaluating powers with billions of digits. An independent [Python script](../scripts/cycle_receipts.py) checks the comparisons by rational bounds on a logarithm series.

The [local-minimum proof](../CollatzMarks/Turns.lean) charges the extra unit only when an even input leads to an odd one. It measures an odd state x by x+1 and an even state by x. Across successive odd inputs the shifted value scales exactly by 3/2. If m counts the local minima, a full return above F satisfies

```text
2^p × F^m ≤ 3^s × (F+1)^m.
```

This is the same minimum count used in the reference m-cycle definition. The two extreme power comparisons constrain the pair. The additional minimum count constrains the pattern in which the steps can occur. Neither produces an orbit.

## The finite test still open

Let V = 2^71. A second tree with 591 leaves works above the floor G = floor(4V/3), with at most 72 steps per block. Therefore, given convergence through V, a shorter cycle would have to contain a smallest value x with all of the following properties.

- V < x ≤ G.
- x leaves remainder 7 modulo 12. A smaller forward step, or a preimage below V, rules out the other residues. A cycle above 2 cannot contain a multiple of three.
- For every i from 1 to 68, the odd count u in the first i shortcuts from x satisfies `6586818670 × i < 10439860591 × u`.

The 68-bit address and the residue modulo three together leave at most one number in this interval. A binary split advances the odd score on exactly one child. The [integer recurrence](../CollatzMarks/GateCount.lean) counts exactly **364,249,198,012,174,112** eligible binary addresses. That is an upper bound on the number of candidate integers, less than 1/6,400 of the size of the original verification range. The interval and residue tests may discard additional addresses.

It would suffice to prove that each surviving integer eventually drops below itself. **That sweep has not been completed.** As a control, 2^71 + 1,055 passes the filter and drops below its start after 110 shortcuts. The [control client](../checks/CycleControls.lean) checks this example, the insufficiency of the shorter 21-step tree, and the exact inequalities for the exceptional pair.

A [later test](THREE-CLOCKS.md#a-smaller-finite-test-for-the-period-bound) uses the least failing start prime to three. Its upper bound is 222,903,255,476,944,609. It retains the same external floor and allows a smaller companion to discharge an address.

## Replay

```sh
python3 -B scripts/cycle_receipts.py
lake env lean -DwarningAsError=true checks/CycleControls.lean
python3 -B scripts/verify.py --upstream /path/to/formal-conjectures
```

The last command uses the specified pinned checkout for the additional comparison. The core uses only Lean and Mathlib. [How this bounds a finite reader](AFTER-THE-BITS.md)
