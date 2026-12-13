import CollatzMarks.Mixed.ChildData
import CollatzMarks.Mixed.Nested
import CollatzMarks.Mixed.Seeds
import CollatzMarks.Mixed.Batch
import Mathlib.Tactic.FinCases

/-! The proposed direction of elimination is checked on every
row, irrespective of which trit labels might eventually be retained. -/
namespace ChildCensus
open CollatzMarks CollatzMarks.Mixed CollatzMarks.Mixed.ChildData
open CollatzMarks.Mixed.Split
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
set_option Elab.async false

def board := table seeds picks

private theorem direction_group (j : Fin 10) :
    ∀ r ∈ Batch.slice 460 j.val board, priority 18 r=true := by
  fin_cases j <;> as_aux_lemma => decide +kernel

theorem count_rows : board.length=4600 := by decide +kernel

theorem priorities : ∀ r ∈ board, priority 18 r=true :=
  Batch.every (n:=10) (width:=460) (by rw [count_rows]) direction_group

#print axioms priorities
end ChildCensus
