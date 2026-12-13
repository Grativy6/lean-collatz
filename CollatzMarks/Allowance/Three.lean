import CollatzMarks.Allowance.Early

/-! With eleven extra odds, three checkpoints can share as long a
forward parity record as requested. Their first meetings are at
three, nineteen and four hundred fifteen ordinary steps. -/
namespace CollatzMarks.Allowance
open First158
variable {t r : ℕ}

theorem class129 (row : t%2^238=index) (trit : t%243=129) (h : ℕ) :
    Side.By t 11 h ↔ 415 ≤ h := by
  have paid : 3^5 ∣ 32*t+3 := by change 243 ∣ 32*t+3; omega
  exact at_any_price row (tag paid) (by decide) h

theorem mix (r L floor : ℕ) (bound : r < 243) :
    ∃ t, floor < t ∧ t%243=r ∧ t%2^238=index ∧
      Carry.Same L (Side.home t) (Side.home index) := by
  let k := max L 238
  let w := Nat.chineseRemainder ((by decide : Nat.Coprime 2 243).pow_left k) index r
  let z := 2^k*243
  let t := w.val + z*(floor+1)
  have a : t ≡ index [MOD 2^k] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right (2^k) 243)
      (floor+1))).trans w.property.1
  have b : t ≡ r [MOD 243] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left 243 (2^k))
      (floor+1))).trans w.property.2
  have low : floor+1 ≤ z*(floor+1) := Nat.le_mul_of_pos_left _ (by unfold z; positivity)
  have wide := a.of_dvd (pow_dvd_pow 2 (le_max_right L 238))
  have same := a.of_dvd (pow_dvd_pow 2 (le_max_left L 238))
  exact ⟨t,by unfold t; omega, (show t%243=r%243 from b).trans (Nat.mod_eq_of_lt bound),
    (show t%2^238=index%2^238 from wide).trans
      (Nat.mod_eq_of_lt (by unfold index; decide +kernel)),
    (Carry.same_iff ..).mpr ((same.mul_left 8957952).add_left 852989)⟩

theorem three_times (L floor : ℕ) :
    ∃ t u v, floor < t ∧ floor < u ∧ floor < v ∧
      Carry.Same L (Side.home t) (Side.home u) ∧
      Carry.Same L (Side.home u) (Side.home v) ∧
      (∀ h, Side.By t 11 h ↔ 3 ≤ h) ∧
      (∀ h, Side.By u 11 h ↔ 19 ≤ h) ∧
      (∀ h, Side.By v 11 h ↔ 415 ≤ h) := by
  obtain ⟨t,ht,ta,_,a⟩ := mix 53 L floor (by decide)
  obtain ⟨u,hu,tb,_,b⟩ := mix 150 L floor (by decide)
  obtain ⟨v,hv,tc,yes,c⟩ := mix 129 L floor (by decide)
  rw [Carry.same_iff] at a b c
  exact ⟨t,u,v,ht,hu,hv,(Carry.same_iff ..).mpr (a.trans b.symm),
    (Carry.same_iff ..).mpr (b.trans c.symm),fast_time ta,late_time tb,class129 yes tc⟩

end CollatzMarks.Allowance
