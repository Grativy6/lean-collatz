import CollatzMarks.Across.Column

/-! With a parent address and an arbitrary finite forward
parity record, there is always a negative continuation for the
direct question. A positive one exists exactly on the touched
parents. Neither continuation imposes an upper bound on size. -/
namespace CollatzMarks.Across
open LocalFloor Thin Finset
variable {n m d : ℕ}

def Same (L n m : ℕ) := key n=key m ∧ Carry.Same L n m

private theorem shifted (n L floor j : ℕ) :
    let m := start n (2^L*(floor+1)+2^L*j)
    floor < m ∧ Same L n m := by
  have big := Nat.le_mul_of_pos_left (floor+1) (Nat.two_pow_pos L)
  refine ⟨by unfold start; omega,(fixed ..).symm,(Carry.same_iff ..).mpr ?_⟩
  apply Nat.ModEq.symm
  exact Nat.add_modEq_left_iff.mpr
    (dvd_mul_of_dvd_right (dvd_add (dvd_mul_right ..) (dvd_mul_right ..)) _)

theorem negative (ok : key n ∈ live) (L floor : ℕ) :
    ∃ m > floor, Same L n m ∧ ¬Direct m 12 := by
  obtain ⟨j,_,u⟩ := uncut ok (2^L*(floor+1)) L
  obtain ⟨large,same⟩ := shifted n L floor j
  exact ⟨_,large,same,((keep _).mp u).2⟩

theorem positive (ok : key n ∈ live) (L floor : ℕ) :
    (∃ m > floor, Same L n m ∧ Direct m 12) ↔ 0 < height (n%2187) := by
  constructor
  · rintro ⟨m,_,same,hit⟩
    have h : key m ∈ live := by rw [←same.1]; exact ok
    have col : n%2187=m%2187 := congrArg Prod.snd same.1
    rw [col,←uniform m 0 0]
    have eq : start m (0+2^0*0)=m := by simp [start]
    have yes := (exact_hit h 0 0 0).mpr (by rw [eq]; exact hit)
    exact card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_range.mpr (by decide),yes⟩⟩
  intro high
  rw [←uniform n (2^L*(floor+1)) L] at high
  obtain ⟨j,mem⟩ := card_pos.mp high
  obtain ⟨large,same⟩ := shifted n L floor j
  exact ⟨_,large,same,(exact_hit ok _ _ _).mp (mem_filter.mp mem).2⟩

theorem touched_iff (ok : key n ∈ live) (L floor : ℕ) :
    key n ∈ touched ↔
      (∃ u > floor, Same L n u ∧ Direct u 12) ∧
      (∃ v > floor, Same L n v ∧ ¬Direct v 12) := by
  rw [touched,mem_filter,and_iff_right ok,and_iff_left (negative ok L floor),positive ok L floor]
  rfl

theorem numbers :
    height 137=591 ∧ height 59=1 ∧ height 5=0 ∧
    44070-21659=22411 := by decide +kernel

theorem both_at_137 (ok : key n ∈ live) (column : n%2187=137) (L floor : ℕ) :
    (∃ u > floor, Same L n u ∧ Direct u 12) ∧
    (∃ v > floor, Same L n v ∧ ¬Direct v 12) := by
  refine ⟨(positive ok L floor).mpr ?_,negative ok L floor⟩
  rw [column,numbers.1]; decide

end CollatzMarks.Across
