import CollatzMarks.Across.Count
import CollatzMarks.Across.Table

/-! Decode one population without re-running the tree. -/
namespace CollatzMarks.Across.Tree
variable {j k a b : ℕ}

theorem radix_pos (k : ℕ) : 0 < radix k := by unfold radix; positivity

theorem fits (k : ℕ) (t : Tree) : pack k t < radix k := by
  induction k generalizing t with
  | zero => exact (bound 6 t).trans_lt (by decide : 3^6 < radix 0)
  | succ k ih =>
    have grow {a b d : ℕ} (low : a < radix k) (high : b < d) :
        a+radix k*b < radix k*d := by
      refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _ high)
      rw [Nat.mul_succ];omega
    have eq : radix (k+1) = radix k * (radix k * radix k) := by
      unfold radix
      rw [pow_succ 3, pow_mul, pow_succ _ 2, pow_two]; ring
    rw [eq,pack]
    exact grow (ih _) (grow (ih _) (ih _))

theorem idx (k n : ℕ) : index k n < 3^k := by
  induction k generalizing n with
  | zero => simp [index]
  | succ k ih =>
    have := ih (n/3)
    have lo := Nat.mul_le_mul_right (3^k) (show n%3 ≤ 2 by omega)
    rw [index,pow_succ']; omega

theorem slot_low (k : ℕ) (small : j < 3^k) (b : ℕ) :
    slot (a+radix k*b) j = slot a j := by
  have take (x : ℕ) : slot x j = (x%1024^(j+1))/1024^j := by
    rw [slot,pow_succ,Nat.mod_mul_right_div_self]
  have dv := pow_dvd_pow 1024 (show j+1 ≤ 3^k from small)
  obtain ⟨q,eq⟩ := dv
  rw [take,take,radix,eq,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem slot_high (low : a < radix k) (b j : ℕ) :
    slot (a+radix k*b) (3^k+j) = slot b j := by
  rw [slot,pow_add,←Nat.div_div_eq_div_mul]
  change (a+radix k*b)/radix k/1024^j%1024=_
  rw [Nat.add_mul_div_left _ _ (radix_pos k),Nat.div_eq_of_lt low,Nat.zero_add]
  rfl

theorem extract (t : Tree) (k n : ℕ) :
    slot (pack k t) (index k n)=count 6 (skip k t n) := by
  induction k generalizing n t with
  | zero =>
    have small := (bound 6 t).trans_lt (by decide : 3^6 < 1024)
    simp [index,pack,skip,slot,Nat.mod_eq_of_lt small]
  | succ k ih =>
    rw [pack,index,skip]
    rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with a|a|a
    · rw [a,Nat.zero_mul,Nat.zero_add,slot_low k (idx ..),ih]
    · rw [a,Nat.one_mul,slot_high (fits ..),slot_low k (idx ..),ih]
    rw [a,Nat.two_mul,Nat.add_assoc,slot_high (fits ..),slot_high (fits ..),ih]

end CollatzMarks.Across.Tree
