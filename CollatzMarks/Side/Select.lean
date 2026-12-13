import CollatzMarks.Side.Entry
import CollatzMarks.Beyond.Label

/-! Choose a long rise and pay for enough subsequent halvings.
The binary condition fixes the landing. The coprime ternary
condition buys the exclusion interval independently. -/
namespace CollatzMarks.Side
open private affine from CollatzMarks.Beyond.Label
variable {r k t v : ℕ}

def width (r : ℕ) := 2*r+2

def selected (r k t : ℕ) :=
  3^r*(turn t+1) ≡ 2^r*(1+2^width r) [MOD 2^(r+(width r+2))] ∧
  3^k∣32*t+3

instance : Decidable (selected r k t) := by unfold selected;infer_instance

theorem cost_free (s : selected r k t) : 3^(6+k+1)∣input t := by
  rw [show 6+k+1=7+k by omega,pow_add,show input t=3^7*(32*t+3) by unfold input;ring]
  exact Nat.mul_dvd_mul_left _ s.2

theorem choose_both (r k : ℕ) : ∃ t, selected r k t := by
  let d := r+(width r+2)
  have unit : Nat.Coprime (2^d) (3^r*14348907) :=
    ((by decide : Nat.Coprime 2 3).pow_right r).mul_right
      (by decide : Nat.Coprime 2 14348907) |>.pow_left d
  obtain ⟨a,eq⟩ := affine unit (Nat.two_pow_pos _) (by positivity)
    (3^r*1366329) (2^r*(1+2^width r))
  obtain ⟨b,trit⟩ := affine ((by decide : Nat.Coprime 3 32).pow_left k)
    (by positivity) (by decide) 3 0
  let w := Nat.chineseRemainder (((by decide : Nat.Coprime 2 3).pow_left d).pow_right k) a b
  refine ⟨w.val,?_,Nat.modEq_zero_iff_dvd.mp (((w.property.2.mul_left 32).add_right 3).trans trit)⟩
  rw [show 3^r*(turn w.val+1)=3^r*14348907*w.val+3^r*1366329 by unfold turn;ring]
  exact ((w.property.1.mul_left _).add_right _).trans eq

theorem select_iff (s : selected r k t) :
    selected r k v ↔ v ≡ t [MOD 2^(r+(width r+2))*3^k] := by
  rw [←Nat.modEq_and_modEq_iff_modEq_mul (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _)]
  have unit := ((by decide : Nat.Coprime 2 3).pow_left (r+(width r+2))).pow_right r
  constructor
  · intro h
    have v1 := (h.1.trans s.1.symm).cancel_left_of_coprime unit
    have v2 := v1.add_right_cancel' 1
    unfold turn at v2
    have v3 := (Nat.modEq_zero_iff_dvd.mpr h.2).trans (Nat.modEq_zero_iff_dvd.mpr s.2).symm
    exact ⟨(v2.add_left_cancel' _).cancel_left_of_coprime
      ((by decide : Nat.Coprime 2 14348907).pow_left _),
      (v3.add_right_cancel' 3).cancel_left_of_coprime ((by decide : Nat.Coprime 3 32).pow_left _)⟩
  rintro ⟨left,right⟩
  refine ⟨?_,Nat.modEq_zero_iff_dvd.mp (((right.mul_left 32).add_right 3).trans
    (Nat.modEq_zero_iff_dvd.mpr s.2))⟩
  exact ((((left.mul_left 14348907).add_left 1366328).add_right 1).mul_left (3^r)).trans s.1

theorem every_lift (s : selected r k t) (m : ℕ) :
    selected r k (t+2^(r+(width r+2))*3^k*m) :=
  (select_iff s).mpr (Nat.add_modEq_left_iff.mpr (dvd_mul_right ..))

end CollatzMarks.Side
