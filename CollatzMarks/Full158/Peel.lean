import CollatzMarks.Full158.Lines

/-! At a positive rise level the last ordinary input must be even.
A second even predecessor would be a visit at four times the
height. The exclusion above forces an odd input instead. -/
namespace CollatzMarks.Full158
open Reverse Entrance
variable {t y p s j b d : ℕ}

theorem no_quad (row : Level t s (j+1) y) (tag : s ≤ 1)
    (lt : p < Side.home t) (mark : p%12=5) : ¬AtCost p (4*y) (j+1+20) := by
  by_cases big : 30 ≤ j+1
  · exact large_no_quad row tag big lt mark
  have testOK : test s (j+1)=true := by
    have cert := small_table ⟨j,by omega⟩
    interval_cases s
    · exact cert.1
    exact cert.2
  obtain ⟨q,small,hit⟩ := lines (a:=0) row (divides (j:=j+1) (s:=s) row) (by omega)
  rw [small] at lt
  have no := Side.priceTree_ok testOK lt mark
  rw [FirstCheckpoint.read_twice,FirstCheckpoint.read_twice,←hit,←Nat.mul_assoc] at no
  exact no

theorem peel (row : Level t s (j+1) y) (tag : s ≤ 1) (lt : p < Side.home t)
    (mark : p%12=5) (dle : d ≤ 12) (visit : AtCost p y (j+1+8+d)) :
    ∃ z, Level t s j z ∧ AtCost p z (j+8+d) := by
  have larger := lt.trans (high row tag)
  have tri : 3 ∣ y+1 := (pow_dvd_pow 3 (by omega : 1 ≤ j+1)).trans (ternary row)
  obtain ⟨l,hit,cost⟩ := visit
  cases l with
  | zero => exact (larger.ne hit).elim
  | succ l =>
    rw [Function.iterate_succ_apply',collatzStep] at hit
    have before : (collatzStep^[l]) p=2*y := by split at hit <;> grind
    rw [oddMoves,before,oddUpdate,if_pos (by omega),Nat.add_zero] at cost
    cases l with
    | zero => rw [Function.iterate_zero_apply] at before; omega
    | succ l =>
      rw [Function.iterate_succ_apply',collatzStep] at before
      rw [oddMoves,oddUpdate] at cost
      split at before
      · next even =>
        rw [Nat.even_iff] at even
        exact False.elim (no_quad row tag lt mark ⟨l,by omega,by omega⟩)
      next odd =>
        rw [Nat.even_iff] at odd
        rw [if_neg odd] at cost
        refine ⟨(collatzStep^[l]) p,?_,l,rfl,by omega⟩
        have step : 3*((collatzStep^[l]) p+1) = 2*(y+1) := by omega
        unfold Level at row ⊢
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
        rw [Nat.mul_left_comm,step,←Nat.mul_assoc,←pow_succ,
          show j+s+1=j+1+s by omega,row,pow_succ',Nat.mul_assoc]

theorem down (row : Level t s j y) (tag : s ≤ 1) (lt : p < Side.home t)
    (mark : p%12=5) (dle : d ≤ 12) (visit : AtCost p y (j+8+d)) :
    ∃ z, Level t s 0 z ∧ AtCost p z (8+d) := by
  induction j generalizing y with
  | zero => exact ⟨y,row,visit⟩
  | succ j ih =>
    obtain ⟨z,rem,go⟩ := peel row tag lt mark dle visit
    exact ih rem go

end CollatzMarks.Full158
