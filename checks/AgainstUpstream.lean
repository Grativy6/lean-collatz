import CollatzMarks
import FormalConjectures.ErdosProblems.«1135»
import Lean.Util.CollectAxioms

/-! This optional client lives outside the independent library. It tests the actual
pinned benchmark definitions and uses only definitions and theorem *types* from it. -/
namespace CollatzMarksCompatibility

example : CollatzMarks.collatzStep = CollatzConjecture.collatzStep := rfl
example : CollatzMarks.CollatzTarget = (type_of% CollatzConjecture.collatz_conjecture) := rfl
example : CollatzMarks.CollatzTarget = (type_of% Erdos1135.erdos_1135) := rfl

theorem specimen : (CollatzConjecture.collatzStep^[162]) 21859 = 1 :=
  CollatzMarks.specimen_reaches_one

theorem conditional (h : CollatzMarks.RemainingDescent) : type_of% Erdos1135.erdos_1135 :=
  CollatzMarks.collatz_iff_remaining.mpr h

/-- The concrete descending family uses the actual benchmark step. -/
theorem returns_seven (q : ℕ) :
    (CollatzConjecture.collatzStep^[7]) (17 + 384 * q) = 5 + 108 * q :=
  (CollatzMarks.return_17 q).1

/-- The remaining return obligation is an explicit hypothesis on the exact benchmark target. -/
theorem return_conditional (h : ∀ n : ℕ, n % 12 = 5 → n % 96 ≠ 77 → n % 384 ≠ 17 →
    CollatzMarks.SmallerReturn n) : type_of% CollatzConjecture.collatz_conjecture :=
  CollatzMarks.collatz_iff_remaining_returns.mpr h

/-- Each verified predecessor supplies the actual existential witness demanded at its start. -/
theorem accepted_start (t : ℕ) :
    ∃ s, (CollatzConjecture.collatzStep^[s]) (CollatzMarks.preimage21859 t) = 1 :=
  ⟨6 * t + 169, (CollatzMarks.preimage21859_first_hit t).1⟩

example : (CollatzConjecture.collatzStep^[169]) 466325 = 1 :=
  (CollatzMarks.preimage21859_first_hit 0).1

/-- The starting hypothesis in a contradiction proof of the exact benchmark target. -/
theorem contradiction_start : (¬ (type_of% CollatzConjecture.collatz_conjecture)) ↔
    ∃ n, CollatzMarks.LeastFailingReturn n :=
  CollatzMarks.counterexample_start_iff

theorem from_no_counterexample (h : ∀ n, ¬CollatzMarks.LeastFailingReturn n) :
    type_of% Erdos1135.erdos_1135 :=
  CollatzMarks.collatz_of_no_least_failing_return h

/-- Neither a single orbit nor the conditional implication alone inhabits the universal target. -/
example : True := by
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := specimen
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := return_conditional
  trivial

open Lean Elab Command in
run_cmd do
  for reference in [``CollatzConjecture.collatz_conjecture, ``Erdos1135.erdos_1135] do
    logInfo m!"Pinned reference {reference} | {← collectAxioms reference}"
  for claim in [``specimen, ``conditional, ``returns_seven, ``return_conditional,
      ``accepted_start, ``contradiction_start, ``from_no_counterexample] do
    let deps ← collectAxioms claim
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{claim} depends on unexpected axiom {ax}"
    logInfo m!"{claim} | {deps}"

end CollatzMarksCompatibility
