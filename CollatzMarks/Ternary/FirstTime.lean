import CollatzMarks.Ternary.TernaryPrice

/-! The first possible odd price also gives the first possible ordinary
clock. Even steps are free in the hypothesis, and the time conclusion
compares against *all* visits, including ones above the stated cap. -/
namespace CollatzMarks.TernaryPrice
open Reverse

def halves (r : ℕ) := Nat.log 2 (3^r)
def time (r : ℕ) := r + halves r

/-- Keep only the last r-1 odd moves. Their source cannot be smaller
than n, even if the original visit used many more odd moves. -/
theorem Least.halves_lower {n r x : ℕ} {w : List ℕ} (least : Least n r)
    (small : x<n) (unit : x%3≠0) (path : History 3 x w n) :
    r≤w.length ∧ halves r≤w.sum := by
  have low : r≤w.length := le_of_not_gt fun lt ↦ small.not_ge (least.lower path unit lt)
  have pos := least.positive path.end_odd
  let a := w.take (w.length-(r-1))
  let b := w.drop (w.length-(r-1))
  have front : 0<a.length := by unfold a; rw [List.length_take];omega
  have tail : b.length+1=r := by unfold b;rw [List.length_drop];omega
  have split : a++b=w := List.take_append_drop _ _
  obtain ⟨p,first,last⟩ := history_append_iff.mp
    (show History 3 x (a++b) n from split.symm ▸ path)
  have high := least.lower last (unit_end first unit) (by omega)
  have rate : 3^b.length ≤ 2^b.sum := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<n by omega)
    exact (Nat.mul_le_mul_left _ high).trans
      ((Nat.le_add_right _ _).trans_eq last.affine.symm)
  have extra := List.length_le_sum_of_one_le _ first.cuts_positive
  have total := List.sum_append (l₁:=a) (l₂:=b)
  rw [split] at total
  refine ⟨low,?_⟩
  have power : 3^r < 2^(w.sum+1) := calc
    _ = 3^b.length*3 := by rw [←tail,pow_succ]
    _ < 2^b.sum*4 := Nat.mul_lt_mul_of_le_of_lt rate (by decide) (Nat.pow_pos (by decide))
    _ = 2^(b.sum+2) := (pow_add (2:ℕ) b.sum 2).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.pow_pos (by decide : 0<3)).ne' power)

theorem Least.best {n F R r x : ℕ} {w : List ℕ} (least : Least n r)
    (floor : F≤n) (gap : Gap F R) (price : r≤R) (path : History 3 x w n)
    (small : x<n) (unit : x%3≠0) (len : w.length=r) : w.sum=halves r := by
  have rate := least.growth path.end_odd floor gap price path small len
  exact Nat.le_antisymm (Nat.le_log_of_pow_le (by decide) rate.le)
    (least.halves_lower small unit path).2

/-- The unrestricted clock and price bounds coincide on one odd witness.
At the same price, all other times differ only by leading halvings. -/
theorem first_both {n F R r : ℕ} (odd : n%2=1) (floor : F≤n)
    (gap : Gap F R) (least : Least n r) (price : r≤R) :
    (∃ p<n, p%3≠0 ∧ p%2=1 ∧ (collatzStep^[time r]) p=n ∧ oddMoves p (time r)=r) ∧
    (∀ p<n, p%3≠0 → ∀ j, (collatzStep^[j]) p=n →
      r ≤ oddMoves p j ∧ oddMoves p j + halves r ≤ j ∧
      (oddMoves p j=r → ∃ a q, p=2^a*q ∧ q%2=1 ∧ j=a+time r)) := by
  constructor
  · obtain ⟨x,lt,u,w,h,len⟩ := least.path odd
    have clock : w.length+w.sum=time r := by
      rw [least.best floor gap price h lt u len,len,time]
    exact ⟨_,lt,u,h.start_odd,clock ▸ h.ordinary,clock ▸ (history_cost h).trans len⟩
  intro p small unit j hit
  obtain ⟨a,q,w,eq,uq,path,cost,clock⟩ := normalize odd unit hit
  have lt := (Nat.le_mul_of_pos_left q (Nat.two_pow_pos a)).trans_lt (eq.symm.trans_lt small)
  obtain ⟨depth,hs⟩ := least.halves_lower lt uq path
  refine ⟨by omega,by omega,?_⟩
  intro minimum
  have he := least.best floor gap price path lt uq (cost.trans minimum)
  exact ⟨a,q,eq,path.start_odd,by unfold time;omega⟩

/-- An inverse word with strictly positive net growth, irrespective of
the size of its source. A positive endpoint then forces that source down. -/
def Saving (n R : ℕ) : Prop :=
  ∃ p w, p%3≠0 ∧ History 3 p w n ∧ w.length≤R ∧ 2^w.sum < 3^w.length

theorem Saving.direct {n R : ℕ} (h : Saving n R) : Direct n R := by
  obtain ⟨p,w,u,route,cap,up⟩ := h
  have large : 0<n := by have := route.end_odd;omega
  apply word_direct route _ u cap
  apply Nat.lt_of_mul_lt_mul_left
  exact ((Nat.le_add_right _ _).trans_eq route.affine.symm).trans_lt
    (Nat.mul_lt_mul_of_pos_right up large)

theorem saving_iff {n F R : ℕ} (odd : n%2=1) (floor : F≤n)
    (gap : Gap F R) : Saving n R ↔ Direct n R := by
  refine ⟨Saving.direct,?_⟩
  intro yes
  obtain ⟨r,cost,least⟩ := least_of_direct yes
  obtain ⟨p,small,unit,w,h,len⟩ := least.path odd
  have up := least.growth odd floor gap cost h small len
  exact ⟨p,w,unit,h,by omega,by rwa [len]⟩

end CollatzMarks.TernaryPrice
