import CollatzMarks.Full158.Reader

/-! The single deadline question at allowance eleven already
requires every factor needed for the entire table. -/
namespace CollatzMarks.Full158
open private remove_threes from CollatzMarks.Side.Modulus
variable {t u m r : ℕ}

def Determines (m d h : ℕ) :=
  ∀ t u, scope t → scope u → Side.home t ≡ Side.home u [MOD m] →
    (Side.By t d h ↔ Side.By u d h)

theorem decide_all (full : 2^250*3^12 ∣ m) {d h : ℕ} (dl : d ≤ 11) (time : h ≤ 415) :
    Determines m d h := by
  intro t u a b eq
  have bin : t%2^238=u%2^238 :=
    (home_binary ..).mp (eq.of_dvd ((dvd_mul_right ..).trans full))
  have tri : t%243=u%243 :=
    (home_ternary ..).mp (eq.of_dvd ((dvd_mul_left ..).trans full))
  rw [complete a dl time,complete b dl time,early,early,right,right,bin,tri]

theorem last_day (ok : scope t) :
    Side.By t 11 415 ↔ t%243=53 ∨ t%243=150 ∨ right t := by
  rw [complete ok le_rfl le_rfl]; simp [early, or_assoc]

theorem negative_arm (lo : r < 243) :
    ∃ t, scope t ∧ ¬right t ∧ t%243=r := by
  let w := Nat.chineseRemainder
    ((by decide : Nat.Coprime 2 243).pow_left 238) (arm false) r
  have e : w.val%2^238=arm false :=
    (show w.val%2^238=arm false%2^238 from w.property.1).trans
      (Nat.mod_eq_of_lt (arm_small false))
  have row := on_arm e
  exact ⟨_,row.1,fun h => Bool.false_ne_true (row.2.mp h),
    (show w.val%243=r%243 from w.property.2).trans (Nat.mod_eq_of_lt lo)⟩

theorem need_binary (know : Determines m 11 415) : 2^250 ∣ m := by
  by_contra miss
  obtain ⟨t,scopeT,left,tag⟩ := negative_arm (by decide : 137 < 243)
  have row : Allowance.domain 0 t := ⟨scopeT,one_dvd _⟩
  obtain ⟨u,_,scopeU,same,opp⟩ := Allowance.collide miss row 0
  have b : right u := (Allowance.answer scopeU).mp
    (opp.mpr (fun h => left ((Allowance.answer row).mp h)))
  have ok : scope u := scopeU.1
  have yes := (know u t ok scopeT same).mp ((last_day ok).mpr (.inr (.inr b)))
  rw [last_day scopeT,tag] at yes
  exact left (by simpa using yes)

private theorem changed {b t : ℕ} (unit : ¬3 ∣ b) (tag : t%243=53) :
    (t+81*b)%243≠53 ∧ (t+81*b)%243≠150 := by omega

theorem need_ternary (know : Determines m 11 415) : 3^12 ∣ m := by
  by_contra miss
  obtain ⟨w,co,share⟩ := remove_threes (k:=11) miss
  obtain ⟨t,openT,left,tag⟩ := negative_arm (by decide : 53 < 243)
  let b := 2^238*w
  let u := t+81*b
  have unit : ¬3 ∣ b := Nat.prime_three.coprime_iff_not_dvd.mp
    (((by decide : Nat.Coprime 3 2).pow_right 238).mul_right co.symm)
  have bin : u ≡ t [MOD 2^238] := Nat.add_modEq_left_iff.mpr
    (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
  have ok : scope u :=
    (show u%2^237=t%2^237 from bin.of_dvd (pow_dvd_pow 2 (by decide))).trans openT
  have no : ¬right u := fun h => left ((show u%2^238=t%2^238 from bin).symm.trans h)
  have same : Side.home u ≡ Side.home t [MOD m] := by
    rw [show Side.home u=Side.home t+(3^11*w)*2^250 by unfold Side.home u b; ring]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left share _)
  have yes := (know u t ok openT same).mpr ((last_day openT).mpr (.inl tag))
  have bad := changed unit tag
  rcases (last_day ok).mp yes with hit | hit | hit
  · exact bad.1 hit
  · exact bad.2 hit
  · exact no hit

theorem exact_modulus (m : ℕ) : Determines m 11 415 ↔ 2^250*3^12 ∣ m := by
  have co := ((by decide : Nat.Coprime 2 3).pow_left 250).pow_right 12
  exact ⟨fun h => co.mul_dvd_of_dvd_of_dvd (need_binary h) (need_ternary h),
    fun h => decide_all h le_rfl le_rfl⟩

end CollatzMarks.Full158
