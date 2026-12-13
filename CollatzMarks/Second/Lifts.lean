import CollatzMarks.Second.Gains

/-! Decode the longer window on the same domain of hard turns.
A uniform modulus has to carry two more binary digits than before. -/
namespace CollatzMarks.Second
open IntervalMap ExitBudget Entrance
open private ternary_fibre from CollatzMarks.Mixed.MixedModulus
open private missing_power from CollatzMarks.Mixed.Modulus
variable {n r x y m B : ℕ}

theorem low_two (rem : n%16=11) : Turn n 2 := by
  let u := (n+1)/4
  have eq : n+1=2^2*u := by unfold u;norm_num;omega
  have h := end_eq eq
  norm_num at eq h
  exact ⟨u,eq,by omega,by omega⟩

theorem low_three (rem : n%32=7) : Turn n 3 := by
  let u := (n+1)/8
  have eq : n+1=2^3*u := by unfold u;norm_num;omega
  have h := end_eq eq
  norm_num at eq h
  exact ⟨u,eq,by omega,by omega⟩

theorem build (B a t : ℕ) (bits : a<64) (digits : t<531441) :
    ∃ x, B≤x ∧ x%64=a ∧ x%531441=t := by
  let z := Nat.chineseRemainder (by decide : Nat.Coprime 64 531441) a t
  let M := 64*531441
  have lo : B≤M*B := Nat.le_mul_of_pos_left _ (by decide)
  refine ⟨z.val+M*B,lo.trans (Nat.le_add_left ..),?_,?_⟩
  · have eq : z.val+M*B ≡ a [MOD 64] :=
      (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) B)).trans z.property.1
    exact (show _=a%64 from eq).trans (Nat.mod_eq_of_lt bits)
  have eq : z.val+M*B ≡ t [MOD 531441] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) B)).trans z.property.2
  exact (show _=t%531441 from eq).trans (Nat.mod_eq_of_lt digits)

def ReadsLater (m B : ℕ) := ∀ x r y s, B≤x → B≤y → Turn x r → Turn y s →
  2≤r → 2≤s → x ≡ y [MOD m] → (Later x r 12 ↔ Later y s 12)

theorem early_three (size : 6^12≤x) (bits : x%64=7) :
    Turn x 3 ∧ (Later x 3 12 ↔ Has x 3 12) := by
  have t := low_three (n:=x) (by omega)
  refine ⟨t,?_⟩
  rw [exact_change t (by decide) size,or_iff_left]
  unfold Added
  omega

private theorem need_trits (large : 6^12≤B) (read : ReadsLater m B) : 531441∣m := by
  by_contra miss
  have co : Nat.Coprime (3^12) 64 := by decide
  have gap : ¬3^(11+1)∣m*64 := fun h => miss (co.dvd_of_dvd_mul_right h)
  obtain ⟨j,low,high⟩ := missing_power gap
  let v := m*64*j
  change 177147∣v at low
  change ¬531441∣v at high
  obtain ⟨x,big,bits,tag⟩ := build B 7 506529 (by decide) (by decide)
  have first : x ≡ 506529 [MOD 177147] :=
    (show x ≡ 506529 [MOD 531441] from tag).of_dvd (by decide : 177147∣531441)
  have last : x+v ≡ 506529 [MOD 177147] :=
    (Nat.add_modEq_left_iff.mpr low).trans first
  have same : x+v ≡ x [MOD m] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  have keep : x+v ≡ x [MOD 64] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have tall := big.trans (Nat.le_add_right x v)
  obtain ⟨ta,aa⟩ := early_three (large.trans big) bits
  obtain ⟨tb,bb⟩ := early_three (large.trans tall) ((show (x+v)%64=x%64 from keep).trans bits)
  have yes := aa.mpr ((ternary_fibre ta (large.trans big) first).mpr tag)
  have ok := (read _ _ _ _ tall big tb ta (by decide) (by decide) same).mpr yes
  have eq := (ternary_fibre tb (large.trans tall) last).mp (bb.mp ok)
  exact high (Nat.add_modEq_left_iff.mp (show x+v ≡ x [MOD 531441] from eq.trans tag.symm))

end CollatzMarks.Second
