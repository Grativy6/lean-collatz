import CollatzMarks.MovingCut.One

/-! At the third tick a new visitor has to come from
( n - 1 ) / 4 by an odd step. Two inverse shortcuts give
two integral tests with different odd allowances. -/
namespace CollatzMarks.MovingCut
open Thin Across Reverse Entrance
open private odds_next from CollatzMarks.Thin
variable {n v q : ℕ}

theorem enter (eq : n=4*v+1) (mark : n%12=5) :
    By n 3 ↔ By n 2 ∨ (v%2=1 ∧ Entry n 0 v) := by
  have odd : n%2≠0 := by omega
  have start : collatzStep n=3*n+1 := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff]; omega)]
  have middle : (collatzStep^[2]) n=2*(3*v+1) := by
    rw [show 2=1+1 by rfl,Function.iterate_succ_apply',Function.iterate_one,start,
      collatzStep,if_pos (by rw [Nat.even_iff];omega)];omega
  have stop : (collatzStep^[3]) n=3*v+1 := by rw [eq,three_steps_four_one]
  have cost : oddMoves n 2=1 := by
    have prev : oddMoves n 1=1 := by simp [oddMoves,oddUpdate,odd]
    rw [oddMoves,prev,Function.iterate_one,start,oddUpdate,if_pos (by omega)]
  have price : oddMoves n 3=1 := by
    rw [oddMoves,cost,middle,oddUpdate,if_pos (by omega)]
  constructor
  · rintro ⟨p,lt,rem,hit⟩
    rw [at_last,stop,price] at hit
    obtain ⟨j,go,paid⟩ := hit
    cases j with
    | zero => rw [Function.iterate_zero_apply] at go; omega
    | succ j =>
      rw [Function.iterate_succ_apply',collatzStep] at go
      rw [oddMoves,oddUpdate] at paid
      split at go
      · next even =>
        rw [Nat.even_iff] at even
        left; refine ⟨p,lt,rem,at_last.mpr ⟨j,?_,?_⟩⟩
        · rw [middle]; omega
        rw [cost]; omega
      next oddY =>
        rw [Nat.even_iff] at oddY
        rw [if_neg oddY] at paid
        have par : v%2=1 := by omega
        obtain ⟨i,same,len⟩ := Cycle.ordinary_to_short par
          (by omega : (collatzStep^[j]) p=v)
        have fee := (Incoming.profile_bill i p).1
        rw [len] at fee
        exact .inr ⟨par,p,lt,rem,i,same,by omega⟩
  rintro (prev|⟨par,p,lt,rem,i,go,cap⟩)
  · obtain ⟨p,lt,rem,yes⟩ := prev
    exact ⟨p,lt,rem,yes.extend (by decide)⟩
  obtain ⟨bill,reach⟩ := Incoming.profile_bill i p
  rw [go] at reach
  refine ⟨p,lt,rem,at_last.mpr ⟨i+odds i p+1,?_,?_⟩⟩
  · rw [Function.iterate_succ_apply',reach,stop,collatzStep,if_neg (by rw [Nat.even_iff]; omega)]
  rw [oddMoves,reach,oddUpdate,if_neg (by omega),bill,price];omega

theorem two_steps (q : ℕ) :
    Entry (5+12*q) 0 (3*q+1) ↔
      Entry (5+12*q) 0 (4*(3*q+1)) ∨ Entry (5+12*q) 1 (4*q+1) := by
  constructor
  · rintro ⟨p,small,mark,i,hit,fee⟩
    cases i with
    | zero => rw [Function.iterate_zero_apply] at hit; omega
    | succ i =>
      rw [Function.iterate_succ_apply',shortcut] at hit
      have first : (shortcut^[i]) p=2*(3*q+1) := by split at hit <;> omega
      rw [odds_next,first,oddUpdate,if_pos (by omega)] at fee
      cases i with
      | zero => rw [Function.iterate_zero_apply] at first;omega
      | succ i =>
        rw [Function.iterate_succ_apply',shortcut] at first
        rw [odds_next,oddUpdate] at fee
        split at first
        · exact .inl ⟨p,small,mark,i,by omega,by omega⟩
        next w =>
          rw [if_neg w] at fee
          exact .inr ⟨p,small,mark,i,by omega,by omega⟩
  rintro (⟨p,lt,rem,i,hit,fee⟩|⟨p,lt,rem,i,hit,fee⟩)
  all_goals
    refine ⟨p,lt,rem,i+2,?_,?_⟩
    · rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hit]
      unfold shortcut; split_ifs <;> omega
    rw [odds_next,odds_next,Function.iterate_succ_apply',hit]
    unfold shortcut oddUpdate; split_ifs <;> omega

def Extra (q : ℕ) := Reach 0 0 (4+12*q) ∨ Reach 0 1 (4*q+1)

theorem three (q : ℕ) :
    By (5+12*q) 3 ↔ One (5+12*q) ∨ (q%2=0 ∧ Extra q) := by
  have mark : (5+12*q)%12=5 := by omega
  rw [enter (by omega : 5+12*q=4*(3*q+1)+1) mark,two mark,one mark,two_steps,
    show 4*(3*q+1)=4+12*q by omega,Extra]
  have a : Band (5+12*q) 0 0 (4+12*q) := by unfold Band; norm_num; omega
  have b : Band (5+12*q) 0 1 (4*q+1) := by unfold Band; norm_num; omega
  rw [entry_iff mark a (by decide),entry_iff mark b (by decide)]
  exact or_congr Iff.rfl (and_congr (by omega) Iff.rfl)

end CollatzMarks.MovingCut
