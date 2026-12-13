import CollatzMarks.Full158.Verdict

/-! One binary choice and one residue modulo 243 suffice on the
declared class. The reader observes a remainder of the original
start, which already contains powers of two and three. -/
namespace CollatzMarks.Full158
open First158
variable {a b r t u : ℕ}

def arm (bit : Bool) := if bit then index else index%2^237

theorem arm_small (bit : Bool) : arm bit < 2^238 := by
  cases bit <;> unfold arm index <;> decide +kernel

theorem address (bits : t%2^238 = arm true ∨ t%2^238 = arm false) : scope t := by
  rcases bits with h|h
  · exact to_scope h
  have eq : t ≡ arm false [MOD 2^238] :=
    h.trans (Nat.mod_eq_of_lt (arm_small false)).symm
  have low : t%2^237=arm false%2^237 := eq.of_dvd (pow_dvd_pow 2 (by decide))
  exact low.trans (by unfold arm index; decide +kernel)

theorem both_arms (ok : scope t) : ∃ bit, t%2^238 = arm bit := by
  unfold scope at ok
  rw [show 238=237+1 by decide,pow_succ 2 237,Nat.mod_mul,ok]
  have either : t/2^237%2=0 ∨ t/2^237%2=1 := by omega
  rcases either with a|a
  · exact ⟨false,by rw [a]; unfold arm index; decide +kernel⟩
  exact ⟨true,by rw [a]; unfold arm index; decide +kernel⟩

theorem on_arm {bit : Bool} (b : t%2^238 = arm bit) :
    scope t ∧ (right t ↔ bit=true) := by
  cases bit
  · refine ⟨address (.inr b),?_⟩
    rw [right,b]; unfold arm index; decide +kernel
  exact ⟨address (.inl b),iff_of_true b rfl⟩

theorem home_binary (t u : ℕ) :
    Side.home t ≡ Side.home u [MOD 2^250] ↔ t ≡ u [MOD 2^238] := by
  have co : Nat.Coprime (2^238) 2187 := (by decide : Nat.Coprime 2 2187).pow_left _
  unfold Side.home
  rw [show (8957952:ℕ)=2^12*2187 by decide,Nat.mul_assoc,Nat.mul_assoc,
    show 250=12+238 by decide,pow_add]
  exact ⟨fun h => (Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos 12).ne'
    (h.add_left_cancel' 852989)).cancel_left_of_coprime co,
    fun h => ((h.mul_left 2187).mul_left' (2^12)).add_left _⟩

theorem home_ternary (t u : ℕ) :
    Side.home t ≡ Side.home u [MOD 3^12] ↔ t ≡ u [MOD 243] := by
  refine ⟨Allowance.enough_trits,fun h => ?_⟩
  unfold Side.home
  rw [show (8957952:ℕ)=3^7*4096 by decide,Nat.mul_assoc,Nat.mul_assoc,
    show 12=7+5 by decide,pow_add]
  exact ((h.mul_left 4096).mul_left' (3^7)).add_left _

theorem recover {x : ℕ} (large : 852989 ≤ x)
    (left : x ≡ Side.home a [MOD 2^250]) (right : x ≡ Side.home b [MOD 3^12]) :
    ∃ t, Side.home t=x := by
  have base1 : x ≡ 852989 [MOD 2^12] :=
    (left.of_dvd (pow_dvd_pow 2 (by decide))).trans
      (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (by decide : 2^12 ∣ 8957952) a))
  have base2 : x ≡ 852989 [MOD 3^7] :=
    (right.of_dvd (pow_dvd_pow 3 (by decide))).trans
      (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (by decide : 3^7 ∣ 8957952) b))
  have base : x ≡ 852989 [MOD 8957952] :=
    (Nat.modEq_and_modEq_iff_modEq_mul
      (((by decide : Nat.Coprime 2 3).pow_left 12).pow_right 7)).mp ⟨base1,base2⟩
  obtain ⟨t,eq⟩ := (Nat.modEq_iff_dvd' large).mp base.symm
  exact ⟨t,by unfold Side.home; omega⟩

end CollatzMarks.Full158
