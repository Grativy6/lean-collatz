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


/-- Nine ordinary benchmark steps rule out a whole family of possible least failures. -/
theorem smaller_ancestor (q : ℕ) :
    (CollatzConjecture.collatzStep^[9]) (233 + 384 * q) = 593 + 972 * q :=
  (CollatzMarks.ancestors_at_593 q).ordinary

/-- A later ordinary return supplies a smaller checkpoint after an initial rise at q = 0. -/
theorem later_return (q : ℕ) :
    (CollatzConjecture.collatzStep^[19]) (7289 + 49152 * q) = 3893 + 26244 * q :=
  (CollatzMarks.later_return_7289 q).1

/-- A proof for every quotient at every surviving address suffices for the benchmark. -/
theorem from_addresses
    (h : ∀ a < 4478976, CollatzMarks.DyadicCandidate a → CollatzMarks.TernaryCandidate a →
      ∀ q : ℕ, ¬CollatzMarks.LeastFailingReturn (a + 4478976 * q)) :
    type_of% CollatzConjecture.collatz_conjecture :=
  CollatzMarks.collatz_iff_no_failing_address.mpr h

/-- The finite certificate uses the benchmark's own ordinary Collatz step. -/
theorem entire_period (n : ℕ) (hn : 0 < n) (hlim : n ≤ 4478976) :
    ∃ t, (CollatzConjecture.collatzStep^[t]) n = 1 :=
  CollatzMarks.reaches_one_through_period n hn hlim

theorem two_starts (q : ℕ) : (CollatzConjecture.collatzStep^[12]) (321 + 512*q) =
    (CollatzConjecture.collatzStep^[12]) (309 + 512*q) :=
  (CollatzMarks.parallel_twelve q).1.trans (CollatzMarks.parallel_twelve q).2.symm

theorem single_address (h : ∀ q, CollatzMarks.ReachesOne (17 + 384*q)) :
    type_of% CollatzConjecture.collatz_conjecture :=
  CollatzMarks.Progression.collatz_iff_seventeen.mpr h

/-- The two finite search clocks refer to the actual ordinary benchmark step. -/
theorem finite_meeting_limit (T B : ℕ) :
    ∃ q ≥ B, CollatzMarks.ReachesOne (17+384*q) ∧
      (∀ i ≤ T, (CollatzConjecture.collatzStep^[i]) (17+384*q) ≠ 1) ∧
      ∀ r < q, ∀ i ≤ T, ∀ j ≤ T,
        (CollatzConjecture.collatzStep^[i]) (17+384*q) ≠
          (CollatzConjecture.collatzStep^[j]) (17+384*r) :=
  CollatzMarks.Window.seventeen_needs_unbounded_search T B

/-- Every index of the form eight times t supplies an ordinary meeting. -/
theorem eight_six_handoff (t : ℕ) :
    (CollatzConjecture.collatzStep^[6]) (5+108*(8*t)) =
      (CollatzConjecture.collatzStep^[10]) (17+384*(6*t)) :=
  CollatzMarks.Handoff.eight_to_six t

theorem higher_index_finish : ∃ t, (CollatzConjecture.collatzStep^[t]) (17+384*43659) = 1 :=
  CollatzMarks.Handoff.converges_by_lower_companion

/-- All indices still have to supply a marked history exceeding the budget. -/
theorem from_eventual_marks (h : ∀ q > 0, ∃ a u w y e,
    4+81*q=2^a*u ∧ CollatzMarks.History 3 u w y ∧ CollatzMarks.Handoff.alignmentPhase y=some e ∧
      CollatzMarks.Handoff.budget a w e) : type_of% CollatzConjecture.collatz_conjecture :=
  CollatzMarks.Handoff.collatz_iff_eventual_budget.mpr h

/-- Neither a single orbit nor the conditional implication alone inhabits the universal target. -/
example : True := by
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := specimen
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := return_conditional
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := from_addresses
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := entire_period
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := single_address
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := from_eventual_marks
  trivial

open Lean Elab Command in
run_cmd do
  for reference in [``CollatzConjecture.collatz_conjecture, ``Erdos1135.erdos_1135] do
    logInfo m!"Pinned reference {reference} | {← collectAxioms reference}"
  for claim in [``specimen, ``conditional, ``returns_seven, ``return_conditional,
      ``accepted_start, ``contradiction_start, ``from_no_counterexample,
      ``smaller_ancestor, ``later_return, ``from_addresses, ``entire_period, ``two_starts, ``single_address, ``finite_meeting_limit,
      ``eight_six_handoff, ``higher_index_finish, ``from_eventual_marks] do
    let deps ← collectAxioms claim
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{claim} depends on unexpected axiom {ax}"
    logInfo m!"{claim} | {deps}"

end CollatzMarksCompatibility
