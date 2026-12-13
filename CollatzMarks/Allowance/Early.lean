import CollatzMarks.Allowance.Offers
import CollatzMarks.Allowance.Modulus

/-! The first twenty steps are classified for every nonnegative
index, irrespective of the length of the subsequent rise. -/
namespace CollatzMarks.Allowance
open Reverse Entrance
variable {t d h : ℕ}

theorem back_one (yes : Side.By t d 20) : Side.By t d 19 := by
  obtain ⟨p,small,mark,hit⟩ := yes
  rw [at_last,(Side.entry t).1,(Side.entry t).2] at hit
  obtain ⟨j,go,cost⟩ := hit
  refine ⟨p,small,mark,at_last.mpr ?_⟩
  rw [(nineteen t).1,(nineteen t).2]
  have up : Side.home t < Side.turn t := by unfold Side.home Side.turn; omega
  have rem : Side.turn t%3 ≠ 1 := by unfold Side.turn; omega
  have eq : cut19.value t = 2*Side.turn t := by unfold cut19 Route.Line.value Side.turn; dsimp; ring
  cases j with
  | zero => exact ((small.trans up).ne go).elim
  | succ j =>
    rw [Function.iterate_succ_apply',collatzStep] at go
    split at go
    · next even =>
      rw [Nat.even_iff] at even
      rw [oddMoves,oddUpdate,if_pos even,Nat.add_zero] at cost
      exact ⟨j,by omega,cost⟩
    omega

theorem necessary (bound : d ≤ 11) (yes : Side.By t d 19) :
    d=11 ∧ (t%243=53 ∨ t%243=150) := by
  obtain ⟨p,lt,mark,hit⟩ := yes
  rw [at_last,(nineteen t).2] at hit
  obtain ⟨j,go,cost⟩ := hit
  obtain ⟨_,fee,q,who⟩ := visitors lt mark go (by omega)
  refine ⟨by omega,?_⟩
  rcases who with a|b <;> omega

theorem early (bound : d ≤ 11) (le : h ≤ 20) :
    Side.By t d h ↔ d=11 ∧ ((t%243=53 ∧ 3 ≤ h) ∨ (t%243=150 ∧ 19 ≤ h)) := by
  constructor
  · intro yes
    obtain ⟨rfl,rem⟩ := necessary bound (back_one (ClockGap.by_later le yes))
    have eq := Nat.div_add_mod t 243
    refine ⟨rfl,?_⟩
    rcases rem with rem|rem
    · left; refine ⟨rem,?_⟩
      by_contra! no
      exact (no_earlier (t/243)).1 (by rw [←rem,eq]; exact ClockGap.by_later (by omega) yes)
    right; refine ⟨rem,?_⟩
    by_contra! no
    exact (no_earlier (t/243)).2 (by rw [←rem,eq]; exact ClockGap.by_later (by omega) yes)
  rintro ⟨rfl,⟨rem,long⟩|⟨rem,long⟩⟩
  · have eq : t=243*(t/243)+53 := by rw [←rem,Nat.div_add_mod]
    obtain ⟨lt,mark,hit,left,right⟩ := first_three (t/243)
    rw [eq]
    exact ⟨_,lt,mark,3,long,31,hit,by rw [left,right]⟩
  have eq : t=243*(t/243)+150 := by rw [←rem,Nat.div_add_mod]
  obtain ⟨lt,mark,hit,left,right⟩ := first_nineteen (t/243)
  rw [eq]
  exact ⟨_,lt,mark,19,long,47,hit,by rw [left,right]⟩

theorem through_twenty : Side.By t 11 20 ↔ t%243=53 ∨ t%243=150 := by
  rw [early le_rfl le_rfl]
  simp

theorem fast_time (tag : t%243=53) (h : ℕ) : Side.By t 11 h ↔ 3 ≤ h := by
  rcases le_total h 20 with le|le
  · rw [early le_rfl le,tag]; simp
  exact iff_of_true (ClockGap.by_later le (through_twenty.mpr (.inl tag))) (by omega)

theorem late_time (tag : t%243=150) (h : ℕ) : Side.By t 11 h ↔ 19 ≤ h := by
  rcases le_total h 20 with le|le
  · rw [early le_rfl le,tag]; simp
  exact iff_of_true (ClockGap.by_later le (through_twenty.mpr (.inr tag))) (by omega)

end CollatzMarks.Allowance
