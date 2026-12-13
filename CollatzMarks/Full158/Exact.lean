import CollatzMarks.Full158.Precision

/-! At price twelve the original input needs one more trit
in a remainder that answers the whole deadline table. -/
namespace CollatzMarks.Full158
open private remove_threes from CollatzMarks.Side.Modulus
variable {t u m r : ℕ}

theorem decide_twelve (full : 2^250*3^13 ∣ m) {d h : ℕ} (dl : d ≤ 12) (time : h ≤ 415) :
    Determines m d h := by
  by_cases last : d=12
  · subst d
    intro t u a b eq
    have bin : t%2^238=u%2^238 :=
      (home_binary ..).mp (eq.of_dvd ((dvd_mul_right ..).trans full))
    have tri : t%729=u%729 :=
      (six_trits ..).mp (eq.of_dvd ((dvd_mul_left ..).trans full))
    rw [complete12 a time,complete12 b time,right,right,bin,tri]
  exact decide_all ((Nat.mul_dvd_mul_left _ (pow_dvd_pow 3 (by decide : 12≤13))).trans full)
    (by omega) time

theorem negative12 (lo : r < 729) :
    ∃ t, scope t ∧ ¬right t ∧ t%729=r := by
  let w := Nat.chineseRemainder
    ((by decide : Nat.Coprime 2 729).pow_left 238) (arm false) r
  have e : w.val%2^238=arm false :=
    (show w.val%2^238=arm false%2^238 from w.property.1).trans
      (Nat.mod_eq_of_lt (arm_small false))
  have row := on_arm e
  exact ⟨_,row.1,fun h => Bool.false_ne_true (row.2.mp h),
    (show w.val%729=r%729 from w.property.2).trans (Nat.mod_eq_of_lt lo)⟩

theorem need_binary12 (know : Determines m 12 415) : 2^250 ∣ m := by
  by_contra miss
  obtain ⟨t,scopeT,left,tag⟩ := negative12 (by decide : 137 < 729)
  have row : Allowance.domain 0 t := ⟨scopeT,one_dvd _⟩
  obtain ⟨u,_,scopeU,same,opp⟩ := Allowance.collide miss row 0
  have b : right u := (Allowance.answer scopeU).mp
    (opp.mpr (fun h => left ((Allowance.answer row).mp h)))
  have ok : scope u := scopeU.1
  have yes := (know u t ok scopeT same).mp ((final12 ok).mpr (.inr b))
  rw [final12 scopeT,tag] at yes
  exact left (yes.resolve_left (by decide))

private theorem moved {b t : ℕ} (unit : ¬3 ∣ b) (tag : t%729=706) :
    ¬qualifies ((t+243*b)%729) := by
  have cases : (t+243*b)%729=220 ∨ (t+243*b)%729=463 := by omega
  rcases cases with a|a <;> rw [a] <;> decide

theorem need_ternary12 (know : Determines m 12 415) : 3^13 ∣ m := by
  by_contra miss
  obtain ⟨w,co,share⟩ := remove_threes (k:=12) miss
  obtain ⟨t,openT,left,tag⟩ := negative12 (by decide : 706 < 729)
  let b := 2^238*w
  let u := t+243*b
  have unit : ¬3 ∣ b := Nat.prime_three.coprime_iff_not_dvd.mp
    (((by decide : Nat.Coprime 3 2).pow_right 238).mul_right co.symm)
  have bin : u ≡ t [MOD 2^238] := Nat.add_modEq_left_iff.mpr
    (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
  have ok : scope u :=
    (show u%2^237=t%2^237 from bin.of_dvd (pow_dvd_pow 2 (by decide))).trans openT
  have no : ¬right u := fun h => left ((show u%2^238=t%2^238 from bin).symm.trans h)
  have same : Side.home u ≡ Side.home t [MOD m] := by
    rw [show Side.home u=Side.home t+(3^12*w)*2^250 by unfold Side.home u b; ring]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left share _)
  have yes := (know u t ok openT same).mpr ((final12 openT).mpr (.inl (.inl tag)))
  exact moved unit tag (((final12 ok).mp yes).resolve_right no)

theorem full_modulus (m : ℕ) : Determines m 12 415 ↔ 2^250*3^13 ∣ m := by
  have co := ((by decide : Nat.Coprime 2 3).pow_left 250).pow_right 13
  exact ⟨fun h => co.mul_dvd_of_dvd_of_dvd (need_binary12 h) (need_ternary12 h),
    fun h => decide_twelve h le_rfl le_rfl⟩

end CollatzMarks.Full158
