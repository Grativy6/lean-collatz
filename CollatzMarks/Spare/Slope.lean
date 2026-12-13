import CollatzMarks.Spare.Sound

/-! At surplus up to ten, at most six unpaired halvings
fit on a candidate at k ≥ 564. A small integer comparison
at that floor then works for all larger starts. -/
namespace CollatzMarks.Spare
open Entrance Thin Incoming IntervalMap PairArrival Halving
open private count_le from CollatzMarks.Window
variable {k c n p t e d r s : ℕ}

private theorem length (price : 3≤c) (high : 564≤k) (small : p<k)
    (cap : e≤11) (le : e≤t)
    (paid : c*2^t*(k+1)≤2*3^e*(p+2^(t-e))) : t≤17 := by
  by_contra! long
  let E := 2^(t-e)
  have big : 128≤E := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7≤t-e)
  have bound : 128*(p+E)≤2*E*(k+1) := by
    have a := Nat.mul_le_mul big small.le
    have b := Nat.mul_le_mul_right E (by omega : 128≤k)
    rw [Nat.mul_comm k E] at b
    rw [Nat.mul_add,Nat.mul_succ,show 2*E*k=2*(E*k) by ring];omega
  have strict : 4*3^e<3*128*2^e := by clear * - cap;interval_cases e <;> decide
  have bad : 128*(2*3^e*(p+E))<128*(c*2^t*(k+1)) := calc
    _ = 2*3^e*(128*(p+E)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bound
    _ = 4*3^e*(E*(k+1)) := by ring
    _ < 3*128*2^e*(E*(k+1)) := Nat.mul_lt_mul_of_pos_right strict (by unfold E;positivity)
    _ ≤ _ := by
      rw [show 2^t=2^e*E by unfold E; rw [←pow_add,Nat.add_sub_of_le le]]
      apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 128 price)))
      exact le_of_eq (by ring)
  exact bad.not_ge (Nat.mul_le_mul_left _ paid)

set_option maxRecDepth 6000 in
private theorem table :
    ∀ C ∈ [3,6], ∀ a ∈ List.range 12, ∀ j ∈ List.range 18, 2≤j → a≤j →
    C*2^j≥2*3^a → 2*3^a*(563+2^(j-a))<C*2^j*565 := by decide +kernel

private theorem slope (shape : c=3 ∨ c=6) (high : 564≤k) (small : p<k)
    (cap : e≤11) (le : e≤t) (many : 2≤t)
    (paid : c*2^t*(k+1)≤2*3^e*(p+2^(t-e))) :
    t≤17 ∧ c*2^t<2*3^e := by
  have len := length (by omega : 3≤c) high small cap le paid
  refine ⟨len,?_⟩
  by_contra! bad
  have start := table c (by simp [shape]) e (List.mem_range.mpr (by omega))
    t (List.mem_range.mpr (by omega)) many le bad
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le high
  have fail : 2*3^e*(p+2^(t-e))<c*2^t*(564+u+1) := calc
    _ ≤ 2*3^e*((563+2^(t-e))+u) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*3^e*(563+2^(t-e))+2*3^e*u := Nat.mul_add _ _ _
    _ < _ := Nat.add_lt_add_of_lt_of_le start (Nat.mul_le_mul_right u bad)
    _ = _ := by ring
  exact fail.not_ge paid

theorem before_wins (odd : n%2=1) (le : k≤n)
    (scale : 2*(shortcut n+1)=c*(k+1)) (shape : c=3 ∨ c=6)
    (high : 564≤k) (cap : d≤10) (hit : Before k n d) :
    Wins (shortcut n) (d+1) c 2 17 := by
  obtain ⟨p,pos,small,t,go,bill⟩ := (compress_before odd le).mp hit
  have many : 2≤t := by
    obtain ⟨twice,hi,_⟩ := turn odd
    by_contra! short
    interval_cases t
    · rw [Function.iterate_zero_apply] at go;omega
    rw [Function.iterate_one,shortcut] at go
    split at go <;> omega
  have growth := rearrange t p
  rw [go] at growth
  have paid : c*2^t*(k+1)≤2*3^(odds t p)*(p+2^(t-odds t p)) := by
    rw [Nat.mul_right_comm,←scale]
    calc
      _ = 2*(2^t*(shortcut n+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ growth
      _ = _ := by ring
  have len := slope shape high small (by omega : odds t p≤11) (count_le ..) many paid
  exact ⟨p,pos,t,len.1,go,bill,len.2⟩

theorem low_floor (q : Stage n r s) (high : 564≤n) (cap : d≤10) :
    Has n r d ↔ flags d 17 n=true := by
  refine ⟨?_,sound_flag q⟩
  have odd : n%2=1 := by have := phase q.turn q.long;omega
  rw [substitute q.turn q.long q.pos cap,quick_iff odd,flags,Bool.or_eq_true,
    first_label odd,PairArrival.price]
  rintro (hit|hit)
  · exact .inl (before_wins odd le_rfl (by have := (turn odd).1;omega) (.inl rfl) high cap hit)
  exact .inr (before_wins (by omega) (by omega) (by rw [head];omega) (.inr rfl) high cap hit)

end CollatzMarks.Spare
