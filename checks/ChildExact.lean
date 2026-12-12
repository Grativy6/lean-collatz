import ChildColumns
import CollatzMarks.Mixed.Batch
import CollatzMarks.Mixed.ChildData
import CollatzMarks.Mixed.Sheet
import Mathlib.Tactic.FinCases

/-! Compute exact survivor counts, sharing the calculation whenever
two blocks have the same trit tests and claim the same charge. -/
namespace ChildCensus
open CollatzMarks CollatzMarks.Mixed CollatzMarks.Mixed.ChildData
open CollatzMarks.Mixed.Sheet

set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
set_option Elab.async false

def profiles := keys (⟨1110,[]⟩::menu)

theorem distinct_prices : profiles.length=59 := by decide +kernel

private theorem blocks (j : Fin 8) :
    ∀ e ∈ Batch.slice 8 j.val profiles, exactPrice Mixed.Split.columns e := by
  fin_cases j <;> as_aux_lemma => decide +kernel

theorem prices : ∀ w ∈ (⟨1110,[]⟩::menu), (w.left (PairArrival.addresses 7 12)).length=w.cap := by
  rw [trit_labels]
  exact exact_of_key (Batch.every (n:=8) (width:=8) (show profiles.length≤8*8 by rw [distinct_prices];decide) blocks)

theorem exact_prices : ∀ w ∈ picks, (w.left (PairArrival.addresses 7 12)).length=w.cap := by
  intro w mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  apply prices
  unfold choose
  cases eq : menu[i]? with
  | none => exact List.mem_cons_self
  | some b =>
    obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp eq
    exact List.mem_cons_of_mem _ (eq ▸ List.getElem_mem h)

theorem checked_prices : ∀ w ∈ picks, priced (PairArrival.addresses 7 12) w :=
  fun w hw => (exact_prices w hw).le

theorem total : capacity picks=9347178 := by decide +kernel

#print axioms exact_prices
#print axioms total
end ChildCensus
