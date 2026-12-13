import CollatzMarks.Mixed.Twelfth

/-! Allow the receiver to see only n modulo M. The full
eleven-surplus reader needed no binary input. At twelve a
factor eight is necessary and sufficient beside the trits. -/
namespace CollatzMarks.Entrance
open IntervalMap ExitBudget
open private missing_power from CollatzMarks.Mixed.Modulus
variable {k m w r s B : ℕ}

def Reads (m B : ℕ) := ∀ k r w s, B≤k → B≤w → Turn k r → Turn w s →
  2≤r → 2≤s → k ≡ w [MOD m] → (Has k r 12 ↔ Has w s 12)

private theorem deep_bits (turn : Turn k 3) : k%8=7 := by
  obtain ⟨u,eq,_,_⟩ := turn
  norm_num at eq
  omega

private theorem ternary_fibre (t : Turn k 3) (size : 6^12≤k)
    (label : k%177147=152235) : Has k 3 12 ↔ k%531441=506529 := by
  rw [twelve_iff t (by decide) size]
  have bits := deep_bits t
  have row := phase t (by decide)
  have rem : k%531441=152235 ∨ k%531441=329382 ∨ k%531441=506529 := by
    have small := Nat.mod_lt k (by decide : 0<531441)
    have h := Nat.mod_add_div (k%531441) 177147
    rw [Nat.mod_mod_of_dvd _ (by decide : 177147∣531441),label] at h
    generalize k%531441/177147=i at h
    have few : i≤2 := by clear * - h small;omega
    rw [←h];interval_cases i <;> decide
  rcases rem with eq|eq|eq
  · rw [same_twelve (w:=2277999) eq bits row,cases_twelve.2.2.1,eq];decide
  · rw [same_twelve (w:=860823) eq bits row,cases_twelve.2.2.2,eq];decide
  rw [same_twelve (w:=3695175) eq bits row,cases_twelve.2.1,eq];decide

private theorem need_three (large : 6^12≤B) (read : Reads m B) : 531441∣m := by
  by_contra miss
  have co := ((by decide : Nat.Coprime 3 2).pow_left 12).pow_right 5
  have loss : ¬3^(11+1)∣m*2^5 := fun h => miss (co.dvd_of_dvd_mul_right h)
  obtain ⟨j,present,absent⟩ := missing_power loss
  let v := m*2^5*j
  change 177147∣v at present
  change ¬531441∣v at absent
  obtain ⟨x,gt,tag,t,_⟩ := every_component (by decide : 0<1) 3 12 506529 B
  have a : x%531441=506529 := tag
  have b : x ≡ 506529 [MOD 177147] := tag.of_dvd (by decide : 177147∣3^12)
  have y := add_multiple t (w:=v) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have same : x+v ≡ x [MOD m] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  have ok := (ternary_fibre t (large.trans gt.le) b).mpr a
  have high : B≤x+v := gt.le.trans (Nat.le_add_right ..)
  have answer := (read _ _ _ _ high gt.le y t (by decide) (by decide) same).mpr ok
  have tag' : x+v ≡ 506529 [MOD 177147] :=
    (show x+v ≡ x [MOD 177147] from Nat.add_modEq_left_iff.mpr present).trans b
  have e := (ternary_fibre y (large.trans high) tag').mp answer
  exact absent (Nat.add_modEq_left_iff.mp (show x+v ≡ x [MOD 531441] from e.trans a.symm))

private theorem shift_by_four (no : ¬8∣m) : ∃ j, m*j%16=4 := by
  have table : (List.range 16).all (fun i => i%8 == 0 ||
      (List.range 16).any (fun j => i*j%16 == 4))=true := by decide +kernel
  have row := List.all_eq_true.mp table (m%16) (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,beq_iff_eq,Nat.mod_mod_of_dvd _ (by decide : 8∣16)] at row
  obtain ⟨j,_,yes⟩ := List.any_eq_true.mp (row.resolve_left (by omega))
  rw [beq_iff_eq] at yes
  exact ⟨j,(show m*j ≡ m%16*j [MOD 16] from (Nat.mod_modEq ..).symm.mul_right _).trans
    (show m%16*j ≡ 4 [MOD 16] from yes)⟩

private theorem need_two (large : 6^12≤B) (read : Reads m B) (three : 531441∣m) :
    8∣m := by
  by_contra miss
  obtain ⟨j,step⟩ := shift_by_four miss
  obtain ⟨x,gt,tag,t,_⟩ := every_component (by decide : 0<1) 3 12 506529 B
  have bits : x%16=7 := by
    obtain ⟨u,eq,odd,_⟩ := t
    clear * - eq odd;norm_num at eq;omega
  have h : (x+m*j)%16=11 := by rw [Nat.add_mod,step,bits]
  have short : Turn (x+m*j) 2 := by
    let u := (x+m*j+1)/4
    have eq : x+m*j+1=2^2*u := by clear * - h;unfold u;norm_num;omega
    have a := end_eq eq
    norm_num at a eq
    clear * - a eq h
    exact ⟨u,eq,by omega,by omega⟩
  have same : x+m*j ≡ x [MOD m] := Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)
  have lo := large.trans gt.le
  have high : B≤x+m*j := gt.le.trans (Nat.le_add_right ..)
  have ok := (split_twelve t (by decide) lo tag).mpr (by decide)
  have yes := (read _ _ _ _ high gt.le short t le_rfl (by decide) same).mpr ok
  have label := (same.of_dvd three).trans (show x ≡ 506529 [MOD 531441] from tag)
  exact (by decide : ¬3≤2) ((split_twelve short le_rfl (large.trans high) label).mp yes)

theorem exact_twelve_modulus (m B : ℕ) (large : 6^12≤B) :
    Reads m B ↔ 4251528∣m := by
  constructor
  · intro read
    have three := need_three large read
    exact (show Nat.Coprime 8 531441 by decide).mul_dvd_of_dvd_of_dvd
      (need_two large read three) three
  intro div k r w s a b x y rx sy tag
  rw [twelve_iff x rx (large.trans a),twelve_iff y sy (large.trans b),
    same_twelve (k:=k) (w:=w) (tag.of_dvd ((by decide : 531441∣4251528).trans div))
      (tag.of_dvd ((by decide : 8∣4251528).trans div)) (phase x rx)]

end CollatzMarks.Entrance
