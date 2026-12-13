import CollatzMarks.Spare.Factor

/-! The record has finite support for every fixed surplus.
The proof allows all ordinary clocks, including arbitrarily
many halvings on the incoming path. -/
namespace CollatzMarks.Spare
open Mirror ExitBudget Entrance
open private envelope profile_end from CollatzMarks.Window
open private ratio from CollatzMarks.Mirror.Charge
open private toll_five from CollatzMarks.Second.Widths
variable {r i b c a w d e : ℕ}

theorem Pays.raise (h : Pays d b c) (le : d≤e) : Pays e b c := by
  apply Nat.lt_of_mul_lt_mul_right (a:=2^d)
  calc
    _ = 2^e*(2^d*2^(b+c)) := by ring
    _ < 2^e*3^d := Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos _)
    _ ≤ _ := by rw [Nat.mul_comm (2^e),Nat.mul_comm (3^e)];exact ratio le

theorem Pays.bits (h : Pays d b c) : b+c<d := by
  by_contra! far
  have bad : 3^d≤2^d*2^(b+c) :=
    calc
      _ ≤ (2*2)^d := Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := by rw [mul_pow];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) far)
  exact (not_lt_of_ge bad) h

theorem Shape.size (h : Shape r i b c a w) (high : 4≤r) :
    w<2^(b+c) ∧ 4^r≤3^r*2^(b+c) := by
  obtain ⟨seed,odd,(⟨pos,prof⟩|⟨neg,lo,go⟩)⟩ := h
  · have upper := (envelope (r+c) w).1
    rw [←profile_end,prof] at upper
    have a3 := seed.1
    have bound : 3^r*(w+1) ≤ 2^r*2^(b+c) :=
      upper.trans ((Nat.mul_le_mul_left _ (show 2^b-a+1≤2^b by omega)).trans_eq (by ring))
    have low := Nat.pow_le_pow_left (by decide : 2≤3) r
    have small := Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right _ low).trans bound) (Nat.two_pow_pos _)
    refine ⟨small,?_⟩
    have first : 3^r≤2^r*2^(b+c) :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos w)).trans bound
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos r)
    calc
      _ ≤ 3^r*3^r := by rw [←mul_pow,←mul_pow];exact Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := Nat.mul_le_mul_left _ first
      _ = _ := by ring
  have bound := seed_bound seed
  have cap : a-2^b≤3*2^b := by omega
  have price := go.limit high (by omega)
  refine ⟨go.small high (by omega) cap,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0<3)
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ lo
    _ ≤ _ := price
    _ ≤ _ := Nat.mul_le_mul_left _ cap
    _ = _ := by ring

theorem Shape.first (h : Shape r i b c a w) (high : 4≤r) (pay : Pays d b c) :
    r<2*d := by
  by_contra! far
  have rate : 3^r*3^d ≤ 4^r*2^d := by
    clear h high pay
    induction r,far using Nat.le_induction with
    | base =>
      rw [pow_mul,pow_mul,←mul_pow,←mul_pow]
      exact Nat.pow_le_pow_left (by decide) _
    | succ k _ ih => rw [pow_succ 3 k,pow_succ 4 k,Nat.mul_right_comm,Nat.mul_right_comm (4^k)];omega
  have win : 4^r*2^d<3^r*3^d := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (h.size high).2) ?_
    rw [Nat.mul_assoc,Nat.mul_comm (2^(b+c))]
    exact Nat.mul_lt_mul_of_pos_left pay (by positivity)
  exact win.not_ge rate

theorem Shape.mirror (h : Shape r i b c a w) (pos : 0 < i) (pay : Pays d b c) :
    Possible false i (d+4) := by
  apply (price_iff ..).mpr
  obtain ⟨big,odd,hit,ct⟩ := h.1
  refine ⟨pos,by omega,a,i+(i+b),big,odd,hit,ct,?_⟩
  have low : 2^d*2^b<3^d := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : b≤b+c))) pay
  rw [show fee false=1 by rfl,one_mul,Nat.add_sub_cancel_left,pow_add 2 i]
  calc
    _ = 64*(2^d*2^b)*2^i := by ring
    _ < 64*3^d*2^i := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left low (by decide))
      (by positivity)
    _ ≤ _ := by rw [pow_add 3 d,Nat.mul_comm 64];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))

theorem Shape.second (h : Shape r i b c a w) (pos : 0 < i) (pay : Pays d b c) :
    i ≤ 2*d+9 := by
  by_contra! far
  exact horizon (d+4) (shorten (by omega) (by omega) (h.mirror pos pay))

theorem Shape.short (h : Shape r i b c a w) (pos : 0 < i)
    (pay : Pays d b c) (cap : d≤11) : i ≤ 4 := by
  by_contra! far
  exact toll_five (shorten (by decide) far (h.mirror pos (pay.raise cap)))

end CollatzMarks.Spare
