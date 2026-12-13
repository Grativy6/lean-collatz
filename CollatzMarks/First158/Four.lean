import CollatzMarks.First158.Lift

/-! At the next even position a candidate can survive the mirror
test. Retain the mirror start and length to identify its entrance. -/
namespace CollatzMarks.First158
open Thin
open private profile_shift from CollatzMarks.Window
variable {a v j c y x : ℕ}

def address80 (j c : ℕ) :=
  (((2*2^80+1)/3)^j%2^80 + 2^80-c)%2^80

theorem low_bits (eq : 3^j*(x+c)=2^80*y+1) (small : c<2^80) :
    odds 80 (address80 j c)=odds 80 x := by
  let u := (2*2^80+1)/3
  have one : 3^j*(x+c) ≡ 1 [MOD 2^80] := by
    rw [eq]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_right ..)
  have power : 3^j*u^j ≡ 1 [MOD 2^80] := by
    rw [←mul_pow]
    simpa only [one_pow] using (by unfold u;decide +kernel : 3*u ≡ 1 [MOD 2^80]).pow j
  have same := (one.trans power.symm).cancel_left_of_coprime
    ((by decide : Nat.Coprime (2^80) 3).pow_right j)
  have pr : u^j ≡ u^j%2^80+2^80 [MOD 2^80] := by
    unfold Nat.ModEq;rw [Nat.add_mod_right,Nat.mod_mod]
  have base : u^j%2^80+2^80=u^j%2^80+2^80-c+c := by omega
  have h := same.trans pr
  rw [base] at h
  have rep : x%2^80=address80 j c := h.add_right_cancel' _
  have line := profile_shift 80 (x/2^80) (x%2^80)
  rw [Nat.div_add_mod] at line
  rw [←rep,odds,odds]
  conv_rhs => rw [line]

def chosen (a v : ℕ) :=
  (a=7 ∧ v=161) ∨ (a=13 ∧ v=162) ∨ (a=47 ∧ v=164) ∨ (a=107 ∧ v=165)
instance : Decidable (chosen a v) := by unfold chosen;infer_instance

def screen (a v : ℕ) :=
  let m := mirror v a
  let j := 158-m.1
  decide (a%2=0 ∨ a%3=0 ∨ m.2≤1 ∨ odds 80 (address80 j m.2)≠j ∨ chosen a v)

end CollatzMarks.First158
