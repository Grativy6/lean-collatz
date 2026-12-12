import CollatzMarks.Mirror.Prices

/-! An attainable minimum has representatives with every compatible
finite binary reading, in every positive orbit component. -/
namespace CollatzMarks.Mirror
open Reverse

/-- The question on *one* original, counting odd moves in the partner. -/
def AtMost (marked : Bool) (r w k : ℕ) : Prop :=
  0<r ∧ 2^r∣w+1 ∧ ∃ p j, p<w ∧ (marked=true → p%12=5) ∧
    fresh w p (2*r-1) j ∧ oddMoves p j ≤ k

def ExactAt (marked : Bool) (r w k : ℕ) : Prop :=
  AtMost marked r w k ∧ ∀ l, AtMost marked r w l → k≤l

theorem AtMost.mono {marked : Bool} {r w k l : ℕ}
    (ok : AtMost marked r w k) (le : k≤l) : AtMost marked r w l := by
  obtain ⟨pos,long,p,j,less,mark,first,price⟩ := ok
  exact ⟨pos,long,p,j,less,mark,first,price.trans le⟩

theorem AtMost.retain {marked : Bool} {r w k d : ℕ}
    (ok : AtMost marked r w k) (keep : 3^d∣w+1) : Retained marked r d k := by
  obtain ⟨pos,long,p,j,less,mark,first,price⟩ := ok
  have cp := ((by decide : Nat.Coprime 2 3).pow_left r).pow_right d
  exact ⟨pos,w,p,j,less,mark,cp.mul_dvd_of_dvd_of_dvd long keep,first,price⟩

/-- The minimum for a class is attained at arbitrarily large *individual*
members of that class. It need not be attained at the supplied reference. -/
theorem dense_price {marked : Bool} {r d k : ℕ} (cover : Covered r d)
    (law : ∀ l, Retained marked r d l ↔ k≤l)
    (B z : ℕ) (hz : 0<z) (ref bits : ℕ) (compatible : 2^r∣ref+1) :
    ∃ w, B<w ∧ Meet w z ∧ w ≡ ref [MOD 2^bits] ∧ 3^d∣w+1 ∧
      ExactAt marked r w k ∧ ¬LeastUnitFailure w := by
  have ok := (law k).mpr le_rfl
  obtain ⟨w,p,j,large,same,low,less,mark,unit,div,first,bill⟩ :=
    realize_retained cover ok B z hz ref bits compatible
  have keep := (dvd_mul_left (3^d) (2^r)).trans div
  refine ⟨w,large,same,low,keep,⟨⟨ok.1,(dvd_mul_right _ _).trans div,
    p,j,less,mark,first,bill.le⟩,fun l h => (law l).mp (h.retain keep)⟩,?_⟩
  exact fun bad => bad.no_meeting less unit ⟨_,_,first.1⟩

/-- For any finite budget there is a compatible original whose first
meeting here costs more, yet which *does* have a smaller partner. -/
theorem dearer (marked : Bool) {r : ℕ} (large : 192≤r)
    (budget B z : ℕ) (hz : 0<z) (ref bits : ℕ) (compatible : 2^r∣ref+1) :
    ∃ w k, B<w ∧ Meet w z ∧ w ≡ ref [MOD 2^bits] ∧ budget<k ∧
      ExactAt marked r w k ∧ ¬LeastUnitFailure w := by
  have cover := all_depths large budget
  obtain ⟨l,price⟩ := least_exists marked (show 0<r+budget by omega)
  have law (j : ℕ) : Retained marked r budget j ↔ l-budget≤j := by
    rw [transfer_price (by omega) cover price]
    omega
  obtain ⟨w,big,same,low,_,exactPrice,good⟩ := dense_price cover law B z hz ref bits compatible
  have limit := (retained_required cover ((law (l-budget)).mpr le_rfl)).1
  exact ⟨w,l-budget,big,same,low,by omega,exactPrice,good⟩

/-- This holds for the same number of final binary digits, the same
component and the same original clock. Raising the requested lower
bound B never removes either of the two possible costs. -/
theorem split17 (marked : Bool) (B z : ℕ) (hz : 0<z) (ref bits : ℕ)
    (compatible : 2^17∣ref+1) :
    ∃ x y, B<x ∧ B<y ∧ Meet x z ∧ Meet y z ∧ x ≡ ref [MOD 2^bits] ∧
      y ≡ ref [MOD 2^bits] ∧ ¬3∣x+1 ∧ 3∣y+1 ∧
      ExactAt marked 17 x (if marked then 50 else 48) ∧
      ExactAt marked 17 y (if marked then 53 else 52) := by
  have one := first_trit (by decide : 0<17)
  have plain (k : ℕ) : Retained marked 17 0 k ↔ (if marked then 50 else 48)≤k := by
    cases marked
    · exact (one_trit_prices k).1
    · exact (one_trit_prices k).2.1
  have more (k : ℕ) : Retained marked 17 1 k ↔ (if marked then 53 else 52)≤k := by
    cases marked
    · exact (one_trit_prices k).2.2.1
    · exact (one_trit_prices k).2.2.2
  obtain ⟨x,lx,cx,bx,_,px,_⟩ := dense_price (one.mono (Nat.zero_le _)) plain B z hz ref bits compatible
  obtain ⟨y,ly,cy,by',keep,py,_⟩ := dense_price one more B z hz ref bits compatible
  refine ⟨x,y,lx,ly,cx,cy,bx,by',?_,keep,px,py⟩
  intro h
  have := (more _).mp (px.1.retain h)
  cases marked <;> contradiction

end CollatzMarks.Mirror
