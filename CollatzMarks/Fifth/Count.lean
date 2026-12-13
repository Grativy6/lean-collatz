import CollatzMarks.Fifth.SmallGrid

/-! Keep the first-arrival populations disjoint. -/
namespace CollatzMarks.Fifth
open Finset LocalFloor Across MovingCut Fourth
variable {n : ℕ}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
set_option Elab.async false in
theorem raw :
    gain5.card=135 ∧ gain6.card=56 ∧
    (gain5.image Prod.fst).card=54 ∧ (gain6.image Prod.fst).card=56 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

noncomputable def left5 := left4 \ gain5
noncomputable def left6 := left5 \ gain6

theorem survives5 (n : ℕ) : label n ∈ left5 ↔ key n∈live ∧ ¬By n 5 := by
  rw [left5,mem_sdiff,survives4,mem5]
  have := monotone (n:=n) (by decide : 4≤5)
  tauto

theorem survives6 (n : ℕ) : label n ∈ left6 ↔ key n∈live ∧ ¬By n 6 := by
  rw [left6,mem_sdiff,survives5,mem6]
  have := monotone (n:=n) (by decide : 5≤6)
  tauto

theorem sub5 : gain5 ⊆ left4 := by
  intro x h
  have ok := ((mem_add _ _ _ _).mp (show x∈additions fifthCodes 128 125 from h)).1
  obtain ⟨n,⟨_,eq⟩,_⟩ := realised ok
  rw [←(show label n=x from eq)] at h ⊢
  obtain ⟨m,_,miss⟩ := (mem5 n).mp h
  exact (survives4 n).mpr ⟨m,miss⟩

theorem sub6 : gain6 ⊆ left5 := by
  intro x h
  have ok := ((mem_add _ _ _ _).mp (show x∈additions sixthCodes 16 9 from h)).1
  obtain ⟨n,⟨_,eq⟩,_⟩ := realised ok
  rw [←(show label n=x from eq)] at h ⊢
  obtain ⟨m,_,miss⟩ := (mem6 n).mp h
  exact (survives5 n).mpr ⟨m,miss⟩

theorem counts : left5.card=30596026 ∧ left6.card=30595970 := by
  rw [left6,card_sdiff_of_subset sub6,left5,card_sdiff_of_subset sub5,
    raw.1,raw.2.1,gains4.2]
  decide

end CollatzMarks.Fifth
