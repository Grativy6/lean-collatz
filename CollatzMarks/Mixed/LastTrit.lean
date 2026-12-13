import CollatzMarks.Mixed.Reading

/-! In the eleven-surplus window a single ten-trit reading has
three lifts with answers yes, no and no, for every long enough turn.
The input clock may start on any of the permitted initial rises. -/
namespace CollatzMarks.Entrance
open IntervalMap Reverse
variable {k r d n w s : ℕ}

theorem two_iff (turn : Turn k r) (long : 2≤r) (size : 6^d≤k) (cap : d≤11) :
    Has k r d ↔ readAt 2 d k=true :=
  read_iff turn long size (by decide) long (depth_three cap)

theorem eleven_congr (left : Turn k r) (right : Turn w s) (a : 2≤r) (b : 2≤s)
    (hk : 6^11≤k) (hw : 6^11≤w) (same : k ≡ w [MOD 177147]) :
    Has k r 11 ↔ Has w s 11 := by
  rw [two_iff left a hk le_rfl,two_iff right b hw le_rfl]
  have first : 2^2∣k+1 := (pow_dvd_pow 2 a).trans ⟨_,left.choose_spec.1⟩
  have second : 2^2∣w+1 := (pow_dvd_pow 2 b).trans ⟨_,right.choose_spec.1⟩
  rw [same_column (d:=11) same first second]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem ordered :
    readAt 2 11 356283=true ∧ readAt 2 11 592479=false ∧ readAt 2 11 120087=false := by
  decide +kernel

theorem last_trit (turn : Turn k r) (long : 2≤r) (size : 6^11≤k)
    (low : k%59049=1989) : Has k r 11 ↔ k%177147=1989 := by
  rw [two_iff turn long size le_rfl]
  have a : 2^2∣k+1 := (pow_dvd_pow 2 long).trans ⟨_,turn.choose_spec.1⟩
  have rem : k%177147=1989 ∨ k%177147=61038 ∨ k%177147=120087 := by
    have small := Nat.mod_lt k (by decide : 0<177147)
    have h := Nat.mod_add_div (k%177147) 59049
    rw [Nat.mod_mod_of_dvd _ (by decide : 59049∣177147),low] at h
    generalize k%177147/59049=t at h
    have few : t≤2 := by omega
    rw [←h];interval_cases t <;> decide
  rcases rem with eq|eq|eq
  · have e : k ≡ 356283 [MOD 3^11] := eq
    rw [same_column e a (by decide),ordered.1,eq];simp
  · have e : k ≡ 592479 [MOD 3^11] := eq
    rw [same_column e a (by decide),ordered.2.1,eq];simp
  · have e : k ≡ 120087 [MOD 3^11] := eq
    rw [same_column e a (by decide),ordered.2.2,eq];simp

end CollatzMarks.Entrance
