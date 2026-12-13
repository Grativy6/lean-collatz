import CollatzMarks.Allowance.Meeting

/-! For any allowance and any chosen precision in base three,
two arbitrarily large addresses can give all the same readings
through 249 shortcut inputs and still require opposite answers. -/
namespace CollatzMarks.Allowance
open First158 ClockGap
variable {k t r : ℕ}

def twin (t r : ℕ) := t + 2^237*3^r

theorem tag (h : 3^k ∣ 32*t+3) : 3^(6+k+1) ∣ Side.input t := by
  rw [show 6+k+1=7+k by omega,pow_add,show Side.input t=3^7*(32*t+3) by unfold Side.input; ring]
  exact Nat.mul_dvd_mul_left _ h

theorem pair (row : t%2^238=index) (paid : 3^k ∣ 32*t+3) (prec : k ≤ r) :
    Carry.Same 249 (Side.home t) (Side.home (twin t r)) ∧
    twin t r ≡ t [MOD 3^r] ∧
    (∀ h, Side.By t (6+k) h ↔ 415 ≤ h) ∧
    ¬Side.By (twin t r) (6+k) 415 := by
  have a := (short_class _).mp (previous ((full_class _).mpr row))
  have b : twin t r%2^237=index%2^237 := by rw [twin,Nat.add_mul_mod_self_left,a]
  have same : twin t r ≡ t [MOD 3^r] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_left ..)
  have more : 3^k ∣ 32*twin t r+3 := Nat.modEq_zero_iff_dvd.mp
    ((((same.of_dvd (pow_dvd_pow 3 prec)).mul_left 32).add_right 3).trans
      (Nat.modEq_zero_iff_dvd.mpr paid))
  refine ⟨(Carry.same_iff ..).mpr (((Carry.same_iff ..).mp (same_parities a)).trans
    ((Carry.same_iff ..).mp (same_parities b)).symm),same,
    at_any_price row (tag paid) (Nat.le_add_right ..),?_⟩
  intro hit
  have eq := ((verdict b (tag more) (le_refl 415)).mp hit).1.trans row.symm
  have m : twin t r ≡ t [MOD 2^238] := eq
  rw [twin,Nat.add_modEq_left_iff,show 238=237+1 by decide,pow_succ] at m
  have even := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos 237) m
  exact (show ¬2 ∣ 3^r from (Odd.pow (by decide : Odd (3:ℕ)) (n:=r)).not_two_dvd_nat) even

theorem arbitrarily_large (k r floor : ℕ) :
    ∃ t u, floor < t ∧ t < u ∧ Carry.Same 249 (Side.home t) (Side.home u) ∧
      u ≡ t [MOD 3^r] ∧ (∀ h, Side.By t (6+k) h ↔ 415 ≤ h) ∧
      ¬Side.By u (6+k) 415 := by
  obtain ⟨x,pick⟩ := Side.choose_both 158 k
  have next := Side.every_lift pick (floor+1)
  let t := x+2^(158+(Side.width 158+2))*3^k*(floor+1)
  have big : floor < t := by
    have grow : floor+1 ≤ 2^(158+(Side.width 158+2))*3^k*(floor+1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    unfold t; omega
  have yes : t%2^238=index :=
    (full_class _).mp (restrict next (by decide : 80 ≤ Side.width 158))
  obtain ⟨par,match3,first,no⟩ := pair yes next.2 (le_max_left k r)
  exact ⟨t,twin t (max k r),big,Nat.lt_add_of_pos_right (by positivity),par,
    match3.of_dvd (pow_dvd_pow 3 (le_max_right k r)),first,no⟩

end CollatzMarks.Allowance
