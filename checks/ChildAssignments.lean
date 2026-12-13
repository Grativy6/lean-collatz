import CollatzMarks.Mixed.ChildData
import CollatzMarks.Mixed.Split
import CollatzMarks.Mixed.Seeds
import CollatzMarks.Mixed.Batch
import Mathlib.Tactic.FinCases

/-! Every child gets a separate check, even when both children
receive the same proposals. The parent list is checked separately. -/
namespace ChildCensus
open CollatzMarks CollatzMarks.Mixed CollatzMarks.Mixed.ChildData
open CollatzMarks.Mixed.Split (both seeds)
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
set_option Elab.async false

private theorem valid_group (j : Fin 16) :
    aligned 19 7 1607 (Batch.slice 575 j.val (both 18 seeds)) (Batch.slice 575 j.val picks)=true := by
  fin_cases j <;> as_aux_lemma => decide +kernel

theorem valid : aligned 19 7 1607 (both 18 seeds) picks=true :=
  Batch.fit (n:=16) (width:=575) (by decide +kernel) (by decide +kernel) valid_group

#print axioms valid
end ChildCensus
