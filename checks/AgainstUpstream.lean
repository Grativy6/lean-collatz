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

open Lean Elab Command in
run_cmd do
  for claim in [``specimen, ``conditional] do
    let deps ← collectAxioms claim
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{claim} depends on unexpected axiom {ax}"
    logInfo m!"{claim} | {deps}"

end CollatzMarksCompatibility
