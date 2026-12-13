import CollatzMarks.Second.Bits

/-! One of the apparent gains already had a visitor. Separate
route discovery from a change in the answer to the original question. -/
namespace CollatzMarks.Second
open IntervalMap Entrance PairArrival
variable {n r : ℕ}

private def sample (a : ℕ) := a+531441*((11-a%8)%8)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem checks :
    gains.all (fun a => sample a%8 == 3 && !twelve (sample a))=true ∧
    twelve 1274627=true ∧ twelve 2266927=false := by decide +kernel

theorem no_old (t : Turn n r) (long : 2≤r) (size : 6^12≤n)
    (new : Added n) : ¬Has n r 12 := by
  rw [twelve_iff t long size]
  have side := phase t long
  rcases new with ⟨bits,mem⟩|⟨bits,ternary⟩
  · let a := n%531441
    have line := List.all_eq_true.mp checks.1 a mem
    rw [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at line
    have eq : n ≡ sample a [MOD 531441] := (Nat.mod_modEq n 531441).symm.trans
      (Nat.left_modEq_add_iff.mpr (dvd_mul_right ..))
    have split : n%8=sample a%8 := by rw [line.1];clear * - bits;omega
    rw [same_twelve eq split side,line.2];decide
  have split : n%8=2266927%8 := by clear * - bits;norm_num;omega
  rw [same_twelve (w:=2266927) ternary split side,checks.2.2];decide

theorem exact_change (t : Turn n r) (long : 2≤r) (size : 6^12≤n) :
    Later n r 12 ↔ Has n r 12 ∨ Added n := by
  have high := (by decide : 7≤6^12).trans size
  rw [complete_window t long high (by decide),twelve_routes le_rfl,Added,
    two_rows t long,three_rows t long]
  have old (two : r=2) (room : 4∣halfway n r+1) (tag : n%531441=211745) :
      Has n r 12 := by
    have bits := (two_rows t long).mpr ⟨two,room⟩
    have b : n%8=1274627%8 := by clear * - bits;norm_num;omega
    rw [twelve_iff t long size,same_twelve (w:=1274627) tag b (phase t long),checks.2.1]
  tauto

theorem exactly_new (t : Turn n r) (long : 2≤r) (size : 6^12≤n) :
    (Later n r 12 ∧ ¬Has n r 12) ↔ Added n := by
  rw [exact_change t long size]
  exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,no_old t long size h⟩⟩

theorem at_eleven (t : Turn n r) (long : 2≤r) (large : 7≤n) :
    Later n r 11 ↔ Has n r 11 ∨ (n%32=27 ∧ n%177147=105180) := by
  rw [complete_window t long large (by decide),two_rows t long]
  simp [Route,first,third,Row.matches,and_left_comm,and_assoc]

theorem early_miss (t : Turn n r) (long : 2≤r) (size : 6^12≤n) (yes : Added n)
    {p : ℕ} (hp : 0<p) (low : p<n) : ¬Seen p n 12 (2*r+3) :=
  fun h => no_old t long size yes ⟨p,hp,low,h⟩

end CollatzMarks.Second
