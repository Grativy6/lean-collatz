import CollatzMarks.ReverseMinimum

/-! A short exact test for reaching an odd state above the original
floor from a smaller checkpoint. Only the odd updates are budgeted. -/
namespace CollatzMarks.ShortReturn
open Reverse

private theorem first {p x k : ℕ} (mark : p%12=5) (odd : x%2=1) (gt : 0<k)
    (e : 3*p+1=2^k*x) : 2≤k := by
  by_contra! bad
  rw [show k=1 by omega] at e
  norm_num at e
  -- A second halving is forced only because the endpoint is odd.
  omega

private theorem lower {x y k : ℕ} (jump : 3*x+1=2^k*y)
    {j : ℕ} (le : j≤k) : 2^j*y ≤ 3*x+1 := by
  rw [jump];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)

theorem patterns {n p y : ℕ} {w : List ℕ} (low : p<n) (mark : p%12=5)
    (high : n≤y) (h : History 3 p w y) (cap : w.length≤3) :
    (w=[2,1] ∧ y%27=20 ∧ 8*y=9*p+7) ∨
    (w=[2,1,1] ∧ y%81=71 ∧ 16*y=27*p+29) := by
  cases h with
  | nil => omega
  | @cons _ a _ i _ _ pi ei tail =>
    have ii := first mark tail.start_odd pi ei
    have i2 := lower ei ii
    norm_num at i2
    cases tail with
    | nil => omega
    | @cons _ b _ j _ _ pj ej rest =>
      have j1 := lower ej pj
      norm_num at j1
      cases rest with
      | nil =>
        have u : i=2 := by
          by_contra ne
          have := lower ei (by omega : 3 ≤ i)
          norm_num at this
          omega
        have v : j=1 := by
          by_contra ne
          have := lower ej (by omega : 2≤j)
          norm_num at this
          omega
        subst i j
        norm_num at ei ej
        exact .inl ⟨rfl,by omega,by omega⟩
      | @cons _ c _ k t _ pk ek endpt =>
        have kt : t=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at cap;omega)
        subst t
        cases endpt
        have k1 := lower ek pk
        norm_num at k1
        have u : i=2 := by
          by_contra ne
          have := lower ei (by omega : 3 ≤ i)
          norm_num at this
          omega
        have v : j=1 := by
          by_contra ne
          have := lower ej (by omega : 2≤j)
          norm_num at this
          omega
        have l : k=1 := by
          by_contra ne
          have := lower ek (by omega : 2≤k)
          norm_num at this
          omega
        subst i j k
        norm_num at ei ej ek
        exact .inr ⟨rfl,by omega,by omega⟩

def optionTwo (n y : ℕ) := y%27=20 ∧ 8*y<9*n+7
def optionThree (n y : ℕ) := y%81=71 ∧ 16*y<27*n+29

def hits (n y p t : ℕ) :=
  p<n ∧ p%12=5 ∧ (collatzStep^[t]) p=y ∧ oddMoves p t≤3

theorem exact {n y p t : ℕ} (odd : y%2=1) (high : n≤y) :
    hits n y p t ↔
      (optionTwo n y ∧ 8*y=9*p+7 ∧ t=5) ∨
      (optionThree n y ∧ 16*y=27*p+29 ∧ t=7) := by
  constructor
  · rintro ⟨lt,mark,arrive,cap⟩
    obtain ⟨w,h,c,r⟩ := history_of_visit (by omega : p%2=1) odd arrive
    rcases patterns lt mark high h (c.trans_le cap) with ⟨rfl,m,e⟩|⟨rfl,m,e⟩
    · norm_num at r
      exact .inl ⟨⟨m,by omega⟩,e,r.symm⟩
    · norm_num at r
      exact .inr ⟨⟨m,by omega⟩,e,r.symm⟩
  · rintro (⟨⟨m,lt⟩,e,rfl⟩|⟨⟨m,lt⟩,e,rfl⟩)
    · have h : History 3 p [2,1] y :=
        history_of_affine (by decide) (by simp) odd (by norm_num [numerator,offset];omega)
      exact ⟨by omega,by omega,h.ordinary,(history_cost h).le.trans (by decide)⟩
    · have h : History 3 p [2,1,1] y :=
        history_of_affine (by decide) (by simp) odd (by norm_num [numerator,offset];omega)
      exact ⟨by omega,by omega,h.ordinary,(history_cost h).le.trans (by decide)⟩

theorem available {n y : ℕ} (odd : y%2=1) (high : n≤y) :
    (∃ p t, hits n y p t) ↔ optionTwo n y ∨ optionThree n y := by
  constructor
  · rintro ⟨p,t,h⟩
    exact ((exact odd high).mp h).imp And.left And.left
  · rintro (h|h)
    · have eq := h.1
      exact ⟨(8*y-7)/9,5,(exact odd high).mpr (.inl ⟨h,by omega,rfl⟩)⟩
    · have eq := h.1
      exact ⟨(16*y-29)/27,7,(exact odd high).mpr (.inr ⟨h,by omega,rfl⟩)⟩

theorem unique {n y p t p' t' : ℕ} (odd : y%2=1) (high : n≤y)
    (l : hits n y p t) (r : hits n y p' t') : p=p' ∧ t=t' := by
  rw [exact odd high,optionTwo,optionThree] at l r
  omega

end CollatzMarks.ShortReturn
