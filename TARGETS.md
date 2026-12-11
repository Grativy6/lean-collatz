# Target and source pins

**Source inspected 11 December 2026.** The canonical problem is in Formal Conjectures, not an established Mathlib theorem. This checkout uses Mathlib independently to avoid importing an admitted benchmark declaration as a proof.

- Formal Conjectures commit: `257e56652a37ca1bc24f201bb6eb248e558ab8c3`
- Lean: `leanprover/lean4:v4.33.1`
- Mathlib commit: `0df444a360eaa60ab8c11dca51a86af692955474` (upstream tag `v4.33.1`)
- [Canonical Collatz source](https://github.com/google-deepmind/formal-conjectures/blob/257e56652a37ca1bc24f201bb6eb248e558ab8c3/FormalConjectures/Wikipedia/CollatzConjecture.lean), Git blob `c121a7ed13bebf8e11ffcc7093bd8ab0a03ba779`.
- [Erdős 1135 alias](https://github.com/google-deepmind/formal-conjectures/blob/257e56652a37ca1bc24f201bb6eb248e558ab8c3/FormalConjectures/ErdosProblems/1135.lean), Git blob `ca327a9626151c21047e1ee0659bf910fa46bdf6`.
- [Upstream Lean pin](https://github.com/google-deepmind/formal-conjectures/blob/257e56652a37ca1bc24f201bb6eb248e558ab8c3/lean-toolchain) and [dependency manifest](https://github.com/google-deepmind/formal-conjectures/blob/257e56652a37ca1bc24f201bb6eb248e558ab8c3/lake-manifest.json).

## Exact primary statement (upstream names)

The following reproduces the mathematical content of the target, not an assertion that it has been proved.

```lean
namespace CollatzConjecture

def collatzStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

-- Required type of collatz_conjecture:
-- (n : ℕ) → n > 0 → ∃ m, collatzStep^[m] n = 1
end CollatzConjecture
```

The standalone Lean module defines the same step in `CollatzMarks` and names its target proposition `CollatzTarget`. Once there is an independent proof, compare it with the pinned upstream definition and exact theorem type in a separate compatibility file. The upstream problem currently uses an admitted proof; never use that declaration, or `Erdos1135.erdos_1135`, as a dependency to solve itself. A type comparison may use `type_of%` without using the theorem as a proof. Audit dependencies of any final receiving proof, including transitively imported axioms.

## Relevant upstream declarations

| Declaration in `CollatzConjecture` | Upstream status / meaning |
|---|---|
| `collatz_conjecture` | Open; all positive natural numbers reach 1. Primary target. |
| `no_nontrivial_collatz_cycles` | Open; excludes positive shortcut-map cycles outside the trivial cycle. A separate open half, not full convergence. |
| `not_isMCycle_101` | Open special case of cycle exclusion. |
| `collatz_conjecture_of_le_two_pow_71` | Classified research solved by the benchmark; its declaration still has an admitted proof. Bařina's finite computation is not a kernel certificate here. |
| `le_period_collatzShortcut` | Classified research solved; explicit lower bound for a nontrivial shortcut cycle, admitted in the pinned file. |
| `two_pow_71_lt_iterate` | Existing conditional proof given the finite verification premise. |
| `diophantine_terminal` | Classified research solved with a linked external formal proof; local declaration admitted. |
| `not_isMCycle_of_le_91_of_barina` | Classified research solved; conditional on the finite verification premise, with external formal-proof link. |
| `IsMCycle.ne_zero`, `isMCycle_one_one`, `isMCycle_one_two` | Existing API/test results. |

`Erdos1135.erdos_1135` has exactly the type of the primary theorem, and is independently admitted in the pinned alias file. Other Collatz-named problems exist (e.g. OEIS stopping-time differences and a base-3 digit conjecture); their names do not make them equivalent to ordinary Collatz. They are not added obligations.

## Reading route

- Bernstein and Lagarias, *The 3x + 1 Conjugacy Map* (1996), [paper landing page](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/3x-1-conjugacy-map/6975BB4A8C46CF6842217043AAF9EC13).
- Terence Tao, *Almost all orbits of the Collatz map attain almost bounded values*, [arXiv:1909.03562](https://arxiv.org/abs/1909.03562). Density conclusions must not be confused with every-integer convergence.
- Bařina, *Improved verification limit for the convergence of the Collatz conjecture* (2025), [DOI](https://doi.org/10.1007/s11227-025-07337-0).

These are literature routes, not a claim of novelty or a report of independently replaying their results.
