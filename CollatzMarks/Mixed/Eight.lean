import CollatzMarks.Mixed.SharpWindow

/-! Eight extra shortcuts miss an entire side of the odd cores.
Only 64 rows are needed. Reducing the two endpoints modulo 3^8
removes the dependence on all but eight low bits of the input. -/
namespace CollatzMarks.Spectrum
open private lift_end from CollatzMarks.Mixed.Slots
open private profile_end from CollatzMarks.Window

private def viewed (x k : ℕ) := (shortcutProfile 8 (3^k*x-1)).2 % 3^8

private theorem exposure {x k : ℕ} (odd : x%4=3) (hk : 8≤k) :
    atEnd x 8 k % 3^8=viewed (x%256) k := by
  have pos : 0<x%2^8 := by norm_num;omega
  have div : 3^8 ∣ 3^(row 8 k x).1*(3^k*(x/2^8)) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 3 hk) _) _
  unfold atEnd exitValue
  rw [profile_end,lift_end pos,Nat.add_mod,Nat.mod_eq_zero_of_dvd div,
    Nat.zero_add,Nat.mod_mod]
  rfl

set_option maxRecDepth 12000 in
private theorem test :
    (List.range 64).all (fun b => (List.range 8).all fun h =>
      (4*b+3 == 107) || (viewed (4*b+3) 16 != viewed (4*b+3) (16-(h+1))))=true := by decide +kernel

private theorem side {u : ℕ} (res : u%8=5 ∨ u%8=7) (r : ℕ) :
    3^r*u%8=5 ∨ 3^r*u%8=7 := by
  induction r with
  | zero => simpa
  | succ r ih => rw [pow_succ',Nat.mul_assoc];omega

theorem unique_phase {u r : ℕ} (pos : 0<u) (far : 16≤r)
    (yes : detects u 8 r=true) : 3^(r-4)*u%256=187 := by
  simp only [detects,Bool.and_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq,
    decide_eq_true_eq] at yes
  obtain ⟨hard,h,small,_,same⟩ := yes
  let x := 3^(r-16)*u
  have odd : x%4=3 := by
    have ex := exit_eq pos r
    have eq : 3^r*u=3^16*x := by
      unfold x; rw [←Nat.mul_assoc,←pow_add, Nat.add_sub_of_le far]
    have m := (show 3^16 ≡ 1 [MOD 4] by decide).mul_right x
    rw [one_mul,←eq,←ex] at m
    change (exitValue u r+1)%4=x%4 at m
    rw [←m,Nat.add_mod,hard]
  have shift (k : ℕ) : atEnd u 8 (k+(r-16))=atEnd x 8 k := by
    unfold atEnd exitValue x;rw [pow_add,Nat.mul_assoc]
  have eq : atEnd x 8 16=atEnd x 8 (16-(h+1)) := by
    rw [←shift,←shift,show 16+(r-16)=r by omega,
      show 16-(h+1)+(r-16)=r-(h+1) by omega,same]
  have lower := congrArg (· % 3^8) eq
  rw [exposure odd (by decide),exposure odd (by omega)] at lower
  let b := x%256/4
  have row := List.all_eq_true.mp test b (List.mem_range.mpr (by unfold b;omega))
  have wrong := List.all_eq_true.mp row h (List.mem_range.mpr small)
  rw [show 4*b+3=x%256 by unfold b;omega,lower] at wrong
  have only : x ≡ 107 [MOD 256] := by
    change x%256=107
    simpa using wrong
  have e : 3^(r-4)*u=3^12*x := by
    unfold x;rw [←Nat.mul_assoc,←pow_add,show 12+(r-16)=r-4 by omega]
  rw [e]
  exact only.mul_left (3^12)

theorem no_phase {u r : ℕ} (res : u%8=5 ∨ u%8=7) (far : 16≤r) :
    ¬ detects u 8 r=true := by
  intro yes
  have a := unique_phase (by omega : 0<u) far yes
  have b := side res (r-4)
  omega

theorem no_eight {u r : ℕ} (big : 3^8≤u) (res : u%8=5 ∨ u%8=7) (far : 16≤r) :
    ¬ Slot u 8 r := by
  have tall := lt_of_lt_of_le (by decide : 3^8<2^16) (Nat.pow_le_pow_right (by decide) far)
  exact fun hit => no_phase res far ((complete big tall).mp hit)

theorem below_nine {t : ℕ} (small : t≤8) (w : ℕ) : ¬Covers t w := by
  intro c
  obtain ⟨r,far,_,hit⟩ := c.extend small (le_refl w) 8191 (by decide) 16 (by decide)
  exact no_eight (by decide) (by decide) far hit

end CollatzMarks.Spectrum
