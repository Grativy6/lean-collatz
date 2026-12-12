import CollatzMarks.Mirror.Shadow
import Mathlib.Data.Finset.Max

/-! An integer bound for the rounding loss of distinct odd values.
The sixth power lets the estimate telescope without logarithms. -/
namespace CollatzMarks.Mirror
open Finset

private theorem increment {a k : ℕ} (big : 2*k+3≤a) :
    (2*k+3)*(3*a-1)^6 ≥ (2*k+1)*(3*a)^6 := by
  have inc : (3*a)^6 ≤ (3*a-1)^6 + 6*(3*a)^5 := by
    generalize 3*a=x
    cases x with
    | zero => simp
    | succ x =>
      rw [Nat.add_sub_cancel]
      ring_nf
      omega
  have cost : (2*k+3)*(6*(3*a)^5) ≤ 2*(3*a)^6 := by
    calc
      _ ≤ a*(6*(3*a)^5) := Nat.mul_le_mul_right _ big
      _ = _ := by ring
  have comp := Nat.mul_le_mul_left (2*k+3) inc
  rw [Nat.mul_add,show (2*k+3)*(3*a)^6=(2*k+1)*(3*a)^6+2*(3*a)^6 by ring] at comp
  omega

/-- Distinct odd values at least three leave enough space under
the largest for the product of all rounding factors to telescope. -/
theorem loss (s : Finset ℕ) (ok : ∀ a∈s, 3≤a ∧ a%2=1) :
    (∏ a ∈ s, 3*a)^6 ≤ (2*s.card+1)*(∏ a ∈ s, (3*a-1))^6 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s gt ih =>
    have new : a∉s := fun h => (gt a h).false
    have old (x : ℕ) (hx : x∈s) := ok x (mem_insert_of_mem hx)
    have size : s.card≤a/2-1 := by
      apply le_trans _ (card_range (a/2-1)).le
      apply card_le_card_of_injOn (fun x => x/2-1)
      · intro x hx
        have := old x hx
        have := gt x hx
        have := ok a (mem_insert_self ..)
        simp only [mem_coe,mem_range];omega
      · intro x hx y hy eq
        have u := old x hx
        have v := old y hy
        dsimp only at eq
        omega
    have large := ok a (mem_insert_self ..)
    have gap := increment (by omega : 2*s.card+3≤a)
    rw [prod_insert new,prod_insert new,card_insert_of_notMem new,mul_pow,mul_pow (3*a-1),
      show 2*(s.card+1)+1=2*s.card+3 by omega]
    calc
      _ ≤ (3*a)^6*((2*s.card+1)*(∏ x ∈ s, (3*x-1))^6) := Nat.mul_le_mul_left _ (ih old)
      _ = (2*s.card+1)*(3*a)^6*(∏ x ∈ s, (3*x-1))^6 := by ring
      _ ≤ (2*s.card+3)*(3*a-1)^6*(∏ x ∈ s, (3*x-1))^6 := Nat.mul_le_mul_right _ gap
      _ = _ := by ring

end CollatzMarks.Mirror
