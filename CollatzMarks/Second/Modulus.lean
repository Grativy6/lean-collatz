import CollatzMarks.Second.Lifts

/-! The last necessary power of two is witnessed by the same
ternary label on a short and a long second rise. -/
namespace CollatzMarks.Second
open IntervalMap Entrance
open private need_trits from CollatzMarks.Second.Lifts
variable {x y m B : ℕ}

theorem switch_three (large : 6^12≤x) (tag : x%531441=141163)
    (bits : x%32=7) : Later x 3 12 ↔ x%64=39 := by
  have t := low_three bits
  have old : ¬Has x 3 12 := by
    have b : x%8=2266927%8 := by clear * - bits;norm_num;omega
    rw [twelve_iff t (by decide) large,same_twelve (w:=2266927) tag b (phase t (by decide))]
    decide +kernel
  rw [exact_change t (by decide) large,or_iff_right old,Added]
  have no : x%32≠27 := by omega
  simp [tag,no]

private theorem shift (no : ¬64∣m) : ∃ j, m*j%64=32 := by
  have table : (List.range 64).all (fun i => i == 0 ||
      (List.range 64).any (fun j => i*j%64 == 32))=true := by decide +kernel
  have row := List.all_eq_true.mp table (m%64) (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,beq_iff_eq] at row
  obtain ⟨j,_,yes⟩ := List.any_eq_true.mp (row.resolve_left (by omega))
  rw [beq_iff_eq] at yes
  exact ⟨j,(show m*j ≡ m%64*j [MOD 64] from (Nat.mod_modEq ..).symm.mul_right _).trans
    (show m%64*j ≡ 32 [MOD 64] from yes)⟩

private theorem need_bits (large : 6^12≤B) (read : ReadsLater m B) (trit : 531441∣m) :
    64∣m := by
  by_contra miss
  obtain ⟨j,step⟩ := shift miss
  obtain ⟨x,big,bits,tag⟩ := build B 7 141163 (by decide) (by decide)
  have next : (x+m*j)%64=39 := by rw [Nat.add_mod,bits,step]
  have a : x%32=7 := by clear * - bits;omega
  have b : (x+m*j)%32=7 := by clear * - next;omega
  have same : x+m*j ≡ x [MOD m] := Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)
  have tag' : (x+m*j)%531441=141163 :=
    (show (x+m*j)%531441=x%531441 from same.of_dvd trit).trans tag
  have hi := big.trans (Nat.le_add_right x (m*j))
  have ok := (switch_three (large.trans hi) tag' b).mpr next
  have change := (read _ _ _ _ hi big (low_three b) (low_three a) (by decide) (by decide) same).mp ok
  exact (show (7:ℕ)≠39 by decide) (bits.symm.trans ((switch_three (large.trans big) tag a).mp change))

theorem modulus (m B : ℕ) (large : 6^12≤B) :
    ReadsLater m B ↔ 34012224∣m := by
  constructor
  · intro read
    have three := need_trits large read
    exact (show Nat.Coprime 64 531441 by decide).mul_dvd_of_dvd_of_dvd
      (need_bits large read three) three
  intro k x r y s a b t u i j tag
  have h64 : x ≡ y [MOD 64] := tag.of_dvd ((by decide : 64∣34012224).trans k)
  have h32 : x%32=y%32 := h64.of_dvd (by decide : 32∣64)
  have same : x ≡ y [MOD 531441] := tag.of_dvd ((by decide : 531441∣34012224).trans k)
  rw [exact_change t i (large.trans a),exact_change u j (large.trans b),
    twelve_iff t i (large.trans a),twelve_iff u j (large.trans b),
    same_twelve same (h64.of_dvd (by decide : 8∣64)) (phase t i)]
  unfold Added
  rw [h32,show x%64=y%64 from h64,show x%531441=y%531441 from same]

end CollatzMarks.Second
