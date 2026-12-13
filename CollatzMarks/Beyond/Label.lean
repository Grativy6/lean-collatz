import CollatzMarks.Beyond.First

/-! A single linear congruence specifies both the repeated
prefix and a partial terminal observation. -/
namespace CollatzMarks.Beyond
open IntervalMap Entrance
variable {n y z x h a b c m t d : ℕ}

def Label (t h z n : ℕ) :=
  243^t*code n ≡ 2^(7*t)*code z [MOD 2^(7*t+h)]

theorem label_iff (odd : z%2=1) (live : 0<h) :
    Label t h z n ↔ ∃ x, Chain n (pairs t) x ∧ x ≡ z [MOD 2^h] := by
  have unit : Nat.Coprime (2^h) 115 := (by decide : Nat.Coprime 2 115).pow_left h
  constructor
  · intro eq
    have small := Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega : 7*t+1≤7*t+h)) eq
    have right : 2^(7*t+1)∣2^(7*t)*code z := by
      rw [pow_succ]
      exact Nat.mul_dvd_mul_left _ (by unfold code;omega)
    have div := Nat.modEq_zero_iff_dvd.mp (small.trans (Nat.modEq_zero_iff_dvd.mpr right))
    have cp := ((by decide : Nat.Coprime 2 243).pow_left (7*t+1)).pow_right t
    obtain ⟨x,chain⟩ := recognize.mpr (cp.dvd_of_dvd_mul_left div)
    rw [Label,←scale chain,pow_add] at eq
    have same := Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos _).ne' eq
    exact ⟨x,chain,(same.add_right_cancel' 227).cancel_left_of_coprime unit⟩
  rintro ⟨x,chain,eq⟩
  rw [Label,←scale chain,pow_add]
  exact (((eq.mul_left 115).add_right 227).mul_left' _)

theorem Label.carry (old : Label t h z n) (same : y ≡ n [MOD 2^(7*t+h)]) :
    Label t h z y := (((same.mul_left 115).add_right 227).mul_left _).trans old

private theorem affine (unit : Nat.Coprime m a) (hm : 0<m) (ha : 0<a) (b c : ℕ) :
    ∃ x, a*x+b ≡ c [MOD m] := by
  let v := Nat.chineseRemainder unit c b
  let y := v.val+m*a*b
  have high : b≤y :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos hm ha)).trans (Nat.le_add_left ..)
  have left : y ≡ c [MOD m] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) _)).trans v.property.1
  have right : y ≡ b [MOD a] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) _)).trans v.property.2
  obtain ⟨x,eq⟩ := (Nat.modEq_iff_exists_eq_add high).mp right.symm
  exact ⟨x,by rwa [Nat.add_comm,←eq]⟩

theorem prescribe (pos : 0<x) (t h z d a B : ℕ) :
    ∃ n>B, Label t h z n ∧ n ≡ a [MOD 3^d] ∧ Meet n x := by
  let l := 7*t+h
  have cp : Nat.Coprime (2^l) (243^t*115) :=
    (((by decide : Nat.Coprime 2 243).pow_left l).pow_right t).mul_right
      ((by decide : Nat.Coprime 2 115).pow_left l)
  obtain ⟨u,eq⟩ := affine cp (Nat.two_pow_pos _) (by positivity)
    (243^t*227) (2^(7*t)*code z)
  have old : Label t h z u := by
    rw [Label,code,Nat.mul_add,←Nat.mul_assoc]
    exact eq
  let w := Nat.chineseRemainder (((by decide : Nat.Coprime 2 3).pow_left l).pow_right d) u a
  obtain ⟨j,large,_,join⟩ := Progression.meets_every_address pos l d w.val (B+1)
  let n := w.val+2^l*3^d*j
  have big : B<n := by
    have := Nat.le_mul_of_pos_left j (by positivity : 0<2^l*3^d)
    unfold n;omega
  exact ⟨n,big,old.carry
    ((Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) _)).trans w.property.1),
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) _)).trans w.property.2,join⟩

end CollatzMarks.Beyond
