import CollatzMarks.Seventh.Fourteen
import CollatzMarks.Seventh.Rows

/-! Measure the union once, then subtract tick six. -/
namespace CollatzMarks.Seventh
open Finset LocalFloor Across
variable {n : ℕ}

noncomputable def hits := Across.grid.filter fun x => cell x=true
noncomputable def left := Across.grid \ hits
noncomputable def touched := live.filter fun x => height (arm x.1) x.2>0

theorem hit (n : ℕ) : label n∈hits ↔ key n∈live ∧ MovingCut.By n 7 := by
  rw [hits,mem_filter,grid_iff]
  exact and_congr_right correct

theorem survives (n : ℕ) : label n∈left ↔ key n∈live ∧ ¬MovingCut.By n 7 := by
  rw [left,mem_sdiff,grid_iff,hit];tauto

theorem nested : left ⊆ Fifth.left6 := by
  intro x hx
  obtain ⟨n,⟨_,eq⟩,_⟩ := realised (mem_sdiff.mp hx).1
  rw [←(show label n=x from eq)] at hx ⊢
  obtain ⟨ok,no⟩ := (survives n).mp hx
  exact (Fifth.survives6 _).mpr ⟨ok, fun yes => no (MovingCut.monotone (by decide) yes)⟩

theorem totals : hits.card=1538857 ∧ touched.card=33823 := by
  have all : hits.card = ∑ x ∈ live, height (arm x.1) x.2 := by
    rw [hits,card_filter,Across.grid,sum_product]
    refine sum_congr rfl ?_
    intro i _
    rw [size]
    exact sum_congr rfl (fun j _ => by simp [Bool.toNat])
  have h := net
  simp only [Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,fee] at h
  simp only [all,touched,card_filter]
  exact h

theorem additions :
    (Fifth.left6 \ left).card=7797 ∧ left.card=30588173 := by
  rw [card_sdiff_of_subset nested,left,card_sdiff_of_subset
    (show hits ⊆ Across.grid from filter_subset _ _),Fifth.counts.2,
    Across.grid_count,totals.1]
  decide

theorem first_contact : (touched \ Fourth.touched4).card=160 := by
  have sub : Fourth.touched4 ⊆ touched := by
    intro x hx
    obtain ⟨ok,positive⟩ := mem_filter.mp hx
    rw [←old_height ok] at positive
    exact mem_filter.mpr ⟨ok,positive.trans_le (Nat.le_add_right ..)⟩
  rw [card_sdiff_of_subset sub,totals.2,Fourth.counts.2]

end CollatzMarks.Seventh
