import CollatzMarks.Allowance.Project

/-! Two short mirror paths reach a fractional affine entrance.
Peel off one or two actual inputs to obtain integral coefficients. -/
namespace CollatzMarks.Allowance
open Thin
open private count_le from CollatzMarks.Window
open private odds_next from CollatzMarks.Thin
variable {q d p i x h : ℕ}

theorem pay (div : 3^(d+1) ∣ q) (cap : odds i p ≤ h+d) :
    3^(odds i p+1) ∣ 3^h*q := by
  apply (pow_dvd_pow 3 (by omega : odds i p+1 ≤ h+(d+1))).trans
  rw [pow_add]
  exact Nat.mul_dvd_mul_left _ div

private theorem pairs (reach : 4*(shortcut (shortcut x)+7) = 675807+6561*q) :
    (x=6561*q+675779 ∧ oddUpdate x+oddUpdate (shortcut x)=0) ∨
    (x=2187*q+225259 ∧ oddUpdate x+oddUpdate (shortcut x)=1) ∨
    (x=729*q+75086 ∧ oddUpdate x+oddUpdate (shortcut x)=2) := by
  unfold shortcut oddUpdate at *
  split_ifs at * <;> omega

theorem seven (cheap : p < 13181+128*q) (mark : p%12 = 5) (div : 3^(d+1) ∣ q)
    (many : 15 ≤ odds i p) (cap : odds i p ≤ 8+d)
    (eq : 4*((shortcut^[i]) p+7) = 675807+6561*q) : False := by
  have len : 15 ≤ i := many.trans (count_le ..)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ i)
  have long : 2 ≤ m := by omega
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at eq
  rw [odds_next,odds_next,Function.iterate_succ_apply',Nat.add_assoc] at many cap
  rcases pairs eq with ⟨line,c⟩|⟨line,c⟩|⟨line,c⟩
  · exact (by decide : ¬675779<675679)
      (project cheap mark long line (pay (h:=8) div (by omega)) (by decide)).1
  · exact (project cheap mark long line (pay (h:=7) div (by omega)) (by decide)).2.1 rfl
  have clock := (project cheap mark long line (pay (h:=6) div (by omega)) (by decide)).2.2.2 rfl
  omega

theorem thirteen (cheap : p < 13181+128*q) (mark : p%12 = 5) (div : 3^(d+1) ∣ q)
    (many : 15 ≤ odds i p) (cap : odds i p ≤ 8+d)
    (eq : 2*((shortcut^[i]) p+13) = 675807+6561*q) : False := by
  have len : 15 ≤ i := many.trans (count_le ..)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i)
  have long : 2 ≤ m := by omega
  rw [Function.iterate_succ_apply',shortcut] at eq
  rw [odds_next,oddUpdate] at cap
  split_ifs at eq cap
  · have line : (shortcut^[m]) p = 6561*q+675781 := by omega
    exact (by decide : ¬675781<675679)
      (project cheap mark long line (pay (h:=8) div (by omega)) (by decide)).1
  have line : (shortcut^[m]) p = 2187*q+225260 := by omega
  exact (project cheap mark long line (pay (h:=7) div (by omega)) (by decide)).2.2.1 rfl

end CollatzMarks.Allowance
