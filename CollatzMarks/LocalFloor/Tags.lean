import CollatzMarks.LocalFloor.Threshold

/-! Home.test at height 12 fixes the exact power of two dividing
the exit plus five. Different repeat counts select disjoint branches. -/
namespace CollatzMarks.LocalFloor
open Thin Climbs
variable {k l t n d : ℕ}

def tag (d n : ℕ) := ∃ k t, 25≤k ∧ 3*k+12≤d ∧ Home.test k 12 t ∧ Home.root t=n

theorem tag_return (h : tag d n) : Return n := by
  obtain ⟨_,_,hi,_,hit,rfl⟩ := h
  exact (passes_yet_met hi hit).2.2

theorem by_repeat (hi : 25≤k) (hit : Home.test k 12 t) :
    ¬2^(3*k+1)∣Home.exit t+5 ∧ 2^(3*k)∣Home.exit t+5 := by
  obtain ⟨u,_,g,_⟩ := (Home.test_iff (by omega : 2≤k) (by decide : 7≤12)).mp hit
  rw [g.src,pow_succ]
  refine ⟨?_,dvd_mul_right _ _⟩
  intro div
  have h := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos (3*k)) div
  have := g.live
  omega

theorem separate (hk : 25≤k) (hl : 25≤l) (a : Home.test k 12 t)
    (b : Home.test l 12 t) : k=l := by
  obtain ⟨no,yes⟩ := by_repeat hk a
  obtain ⟨bad,good⟩ := by_repeat hl b
  rcases lt_trichotomy k l with lt|eq|lt
  · exact False.elim (no ((pow_dvd_pow _ (by omega : 3*k+1≤3*l)).trans good))
  · exact eq
  exact False.elim (bad ((pow_dvd_pow _ (by omega : 3*l+1≤3*k)).trans yes))

theorem retained_tag (hi : 25≤k) (hit : Home.test k 12 t) :
    tag d (Home.root t) ↔ 3*k+12≤d := by
  constructor
  · rintro ⟨l,v,hl,le,other,eq⟩
    have same : v=t := by unfold Home.root at eq;omega
    subst v
    rwa [separate hi hl hit other]
  exact fun le => ⟨k,t,hi,le,hit,rfl⟩

theorem lift_tag (hit : Home.test k 12 t) (low : 3*k+12≤d) :
    Home.test k 12 (2^d+t) :=
  (Home.same hit).mpr (Nat.add_modEq_right_iff.mpr (pow_dvd_pow _ low))

theorem tag_shift (d n : ℕ) : tag d (period d+n) ↔ tag d n := by
  constructor
  · rintro ⟨k,t,hi,le,hit,eq⟩
    have big : 2^d≤t := by unfold Home.root period at eq;omega
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le big
    have same : v ≡ 2^d+v [MOD 2^(3*k+12)] :=
      (Nat.add_modEq_right_iff.mpr (pow_dvd_pow 2 le)).symm
    refine ⟨k,v,hi,le,(Home.same hit).mpr same,?_⟩
    unfold Home.root period at eq
    unfold Home.root
    omega
  rintro ⟨k,t,hi,le,hit,rfl⟩
  refine ⟨k,2^d+t,hi,le,lift_tag hit le,?_⟩
  unfold Home.root period;ring

theorem fresh_time (d : ℕ) :
    (∃ k, 25≤k ∧ 3*k+12=d) ↔ 87≤d ∧ d%3=0 := by
  constructor
  · rintro ⟨k,hi,rfl⟩;omega
  exact fun ok => ⟨(d-12)/3,by omega,by omega⟩

end CollatzMarks.LocalFloor
