import CollatzMarks.Allowance.Precision

/-! Write the two possible entrances in one coordinate.
For s=0 this is the main climb. For s=1 it is the side climb,
one halving farther down. -/
namespace CollatzMarks.Full158
open Thin ClockGap Reverse Entrance
open private count_le from CollatzMarks.Window
variable {j y p t s b : ℕ}

def Level (t s j y : ℕ) := 2^(j+s)*(y+1) = 3^j*(Side.turn t+1)

theorem divides (row : Level t s j y) : 2^(j+s) ∣ Side.turn t+1 :=
  (((by decide : Nat.Coprime 2 3).pow_left (j+s)).pow_right j).dvd_of_dvd_mul_left
    (by rw [←show 2^(j+s)*(y+1)=_ from row]; exact dvd_mul_right ..)

theorem ternary (row : Level t s j y) : 3^j ∣ y+1 :=
  (((by decide : Nat.Coprime 3 2).pow_left j).pow_right (j+s)).dvd_of_dvd_mul_left
    (by rw [show 2^(j+s)*(y+1)=_ from row]; exact dvd_mul_right ..)

theorem high (row : Level t s (j+1) y) (tag : s ≤ 1) :
    Side.home t < y := by
  have size : 4*(Side.home t+1) < 3*(Side.turn t+1) := by
    unfold Side.home Side.turn; omega
  have a : 2^(j+1+s) ≤ 3^j*4 := by
    apply (Nat.pow_le_pow_right (by decide : 0<2) (by omega : j+1+s ≤ j+2)).trans
    rw [pow_add]
    exact Nat.mul_le_mul_right 4 (Nat.pow_le_pow_left (by decide) j)
  apply Nat.lt_of_succ_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(j+1+s))
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ a)
  unfold Level at row
  rw [row,pow_succ,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left size (by positivity)

theorem large_no_quad (row : Level t s j y) (tag : s ≤ 1) (long : 28 ≤ j)
    (lt : p < Side.home t) (mark : p%12=5) : ¬AtCost p (4*y) (j+19) := by
  rintro ⟨b,hit,bill⟩
  have tri : 3^28 ∣ y+1 := (pow_dvd_pow 3 long).trans (ternary row)
  have rem : (4*y)%3 ≠ 1 := by
    have h : 3 ∣ y+1 := (pow_dvd_pow 3 (by decide : 1≤28)).trans tri
    clear * - h; omega
  obtain ⟨i,len,go⟩ := AfterTurn.finish rem hit
  change i+odds i p=b at len
  have fee := (Incoming.profile_bill i p).1
  rw [len] at fee
  have cap : odds i p ≤ j+14+5 := fee.symm.trans_le bill
  have e := Nat.add_sub_of_le (show odds i p ≤ i from count_le ..)
  have norm := (Side.scaled e).2
  rw [go] at norm
  have grow : 3^j*(Side.turn t+1) ≤ 2^(j+s)*(4*y+1) := by
    unfold Level at row
    rw [←row]; exact Nat.mul_le_mul_left _ (by omega)
  have rise : 2^j ≤ Side.turn t+1 := Nat.le_of_dvd (Nat.succ_pos _)
    ((pow_dvd_pow 2 (Nat.le_add_right ..)).trans (divides row))
  have gap : 8*p < 5*(Side.turn t+1) := by
    clear * - lt; unfold Side.home at lt; unfold Side.turn; omega
  have cheap := expensive cap (by omega : s+5+11 ≤ j) rise gap grow
    (by rw [e]; exact norm :
      2^(odds i p+(i-odds i p))*(4*y+1) ≤ 3^odds i p*(p+2^(i-odds i p)))
  have limit : i-odds i p ≤ 13 := (few_even cap cheap).trans (by omega)
  have many : 27 ≤ odds i p := by
    by_contra! low
    have small := too_low (by omega : odds i p ≤ j) cheap
    omega
  have paid := reverse_budget (by omega : p%3≠0) (by decide : 2≤4)
    (by rw [go,←Nat.mul_succ]; exact dvd_mul_of_dvd_right tri 4 :
      3^(27+1) ∣ (shortcut^[i]) p+4) (by decide) many
  have upper := paid.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0<2) (Nat.mul_le_mul_left 2 limit)))
  exact (by decide : ¬25*2^27 ≤ 2^(2*13)*price 4) upper

end CollatzMarks.Full158
