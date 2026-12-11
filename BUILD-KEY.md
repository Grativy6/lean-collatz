# Collatz Marks — construction key

**v0.1 · 11 December 2026 · Prepared for Christopher D. Pang**

> **TRY YOUR BEST. MAKE A BREAKTHROUGH. PROVE THE THING.**

## The destination

Prove the ordinary, unrestricted Collatz conjecture for every positive natural number. The exact receiving statement is `CollatzConjecture.collatz_conjecture` in Google DeepMind's Formal Conjectures, pinned in [TARGETS.md](TARGETS.md). `Erdos1135.erdos_1135` is the same target. The cycle-exclusion statements in that file are also worth attacking if the work reaches them. The final theorem must not depend on the upstream open theorem or a replacement assumption of equivalent strength.

## The starting picture

Chris's seed is to keep the mark when an arithmetic cut occurs. The integer is not the entire object: its ordered history can constrain the arithmetic that produced it. A repeated pattern can have a finite budget, but new patterns can replenish local budgets. What makes the positive loop unavoidable, if it is unavoidable?

For odd `n`, write `3n+1 = 2^k m`, with `m` odd. Carry `k` and the accumulated cut count `K`. The same notation works for positive odd multipliers `a`. The marked recurrence, multiplier residue law, repetition defect, replenishment counterfamily and finite-prefix reconstruction are collected with ordinary mathematical arguments in [docs/MARKED-CUTS.md](docs/MARKED-CUTS.md). These are a clean starting surface, not a solution to the general conjecture. The Python replay and the initial Lean draft sit beside it.

The family of fixed-cut affine maps and its complex extension helped us see the structure. The 2-adic reading is particularly relevant: an infinite cut sequence reconstructs a 2-adic starting point, but an ordinary positive integer is a stronger requirement. Do not mistake arbitrary complex or 2-adic solutions for positive-integer trajectories.

## Open seam

A finite pattern cannot be prohibited merely by its shape: every finite positive cut word has positive integer realizations. Sustaining one noncyclic repeating word forever is impossible for a positive integer, yet a single valid step can create arbitrarily many new repetitions. The unresolved question is whether the *entire* evolving trace can avoid descent forever while reconstructing the same positive integer. An alternative route is welcome. There is no established implication from P versus NP, and no requirement to solve another conjecture first.

The useful receiving bridge is eventual descent: for each `n > 1`, find some actual iterate strictly between zero and `n`. Strong induction then gives the bare upstream target. This is a reduction, not an assumption to hide inside a certificate. Cyclic nontrivial orbits and unbounded nonperiodic orbits both matter.

## Turn the key

Use the pinned Lean/Mathlib environment and the exact upstream statement. Start by replaying the supplied finite evidence and compiling the candidate Lean module; repair any proof-script failures without weakening its mathematical claims. Then pursue the universal statement, or its equivalent eventual-descent obligation, with real mathematical work. Keep the working path flexible. A useful counterexample to an attempted invariant is a result too. Prefer a sharp new theorem or a strictly smaller unresolved bridge over another relabeling of the conjecture.

The project is intended to be a separate repository (`collatz-marks`, provisional name), not a change to CLEAN PEACHES, Branchline, or the RH audit. Source bytes and authorship matter. Leave an auditable trail of the actual derivation, failed attacks, exact theorem statements, build receipts and any remaining hypothesis. A green build of a conditional result does not prove its premise; a declaration backed by an admitted upstream theorem does not count as a proof of that theorem.

**Activation:** Chris can give this key to a Dust/Codex chair with the request: "Turn the Collatz Marks key. Try your best. Prove the actual general Collatz conjecture. Find a bridge if you can. Certify everything genuinely earned, and show me where the rest breaks."
