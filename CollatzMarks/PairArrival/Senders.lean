import CollatzMarks.PairArrival.Joining

/-! At the first crossing the seven-letter word EEEOEEE is available.
The original pair arrives at eight times the marked start. -/
namespace CollatzMarks.PairArrival
open Reverse IntervalMap ExitBudget PairMap

def base (q : ℕ) := 2048*q+7
def mark (q : ℕ) := 1296*q+5
def visitor (q : ℕ) := 864*q+3
def Side (q n : ℕ) := n=2*base q ∨ n=2*base q+1

variable {q n d p j : ℕ}

theorem turn_three (q : ℕ) : Turn (base q) 3 := by
  change Turn (2048*q+7) 3
  convert AfterTurn.pair (64*q) using 2
  unfold AfterTurn.start
  ring

theorem meeting (q : ℕ) : joint (base q) 3=8*mark q := by
  have eq := end_eq (show base q+1=2^3*(256*q+1) by unfold base;ring)
  norm_num at eq
  unfold joint halfway mark
  omega

theorem at_nine (side : Side q n) :
    (collatzStep^[9]) n=8*mark q ∧ oddMoves n 9=4 := by
  rw [←meeting]
  exact pair_path (turn_three q) (by decide) side

private theorem halve {m t : ℕ}
    (step : (collatzStep^[t]) n=2*m ∧ oddMoves n t=4) :
    (collatzStep^[t+1]) n=m ∧ oddMoves n (t+1)=4 := by
  rw [Function.iterate_succ_apply',oddMoves,step.1,step.2]
  simp [collatzStep,oddUpdate]

theorem at_ten (side : Side q n) :
    (collatzStep^[10]) n=4*mark q ∧ oddMoves n 10=4 := by
  apply halve
  rw [←Nat.mul_assoc]
  exact at_nine side

theorem at_eleven (side : Side q n) :
    (collatzStep^[11]) n=2*mark q ∧ oddMoves n 11=4 := by
  apply halve
  rw [←Nat.mul_assoc]
  exact at_ten side

theorem at_twelve (side : Side q n) :
    (collatzStep^[12]) n=mark q ∧ oddMoves n 12=4 := halve (at_eleven side)

theorem ten (digits : base q%3^d≤1) : Guard (base q) (4+d) (4*mark q) := by
  have h := guarded (turn_three q) (by decide) digits
  rw [meeting,show 8*mark q=2*(4*mark q) by ring] at h
  exact fun p => (h p).halve (by unfold base mark;omega) (.inr (by unfold mark;omega))

/-- Every predecessor of a multiple of three is obtained by doubling. -/
theorem powers {v : ℕ} (div : v%3=0) (hit : (collatzStep^[j]) p=v) :
    p=2^j*v := by
  induction j generalizing v with
  | zero => simpa using hit
  | succ j ih =>
    rw [Function.iterate_succ_apply',collatzStep] at hit
    split at hit
    · rename_i even
      rw [Nat.even_iff] at even
      rw [pow_succ,Nat.mul_assoc]
      exact ih (by omega) (by omega)
    omega

/-- All smaller arrivals at the eleventh step. Each pair specifies
the sender and its own ordinary arrival time. -/
theorem senders_for (shield : Stops (base q) (4+d) (4*mark q) p) :
    (p<base q ∧ (collatzStep^[j]) p=2*mark q ∧ oddMoves p j≤4+d) ↔
    (p=visitor q ∧ j=1) ∨ (p=2*visitor q ∧ j=2) := by
  have id : 3*visitor q+1=2*mark q := by unfold visitor mark;omega
  constructor
  · rintro ⟨low,hit,fee⟩
    cases j with
    | zero =>
      rw [Function.iterate_zero_apply] at hit
      unfold base mark at *
      omega
    | succ j =>
      rw [Function.iterate_succ_apply',collatzStep] at hit
      rw [oddMoves] at fee
      split at hit
      · rename_i even
        rw [Nat.even_iff] at even
        exact (low.not_ge (shield j (by omega) (by omega))).elim
      have eq := powers (by unfold visitor;omega : visitor q%3=0)
        (by omega : (collatzStep^[j]) p=visitor q)
      have le : j≤1 := by
        by_contra! more
        have high := Nat.mul_le_mul_right (visitor q)
          (Nat.pow_le_pow_right (by decide : 0<2) (show 2≤j by omega))
        rw [←eq] at high
        norm_num [base,visitor] at low high
        omega
      interval_cases j <;> simp [eq]
  have odd : visitor q%2≠0 := by unfold visitor;omega
  have step : collatzStep (visitor q)=2*mark q := by
    rw [collatzStep,if_neg (by rwa [Nat.even_iff])]
    exact id
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨by unfold visitor base;omega,step,by simp [oddMoves,oddUpdate,odd];omega⟩
  refine ⟨by unfold visitor base;omega,?_,?_⟩
  · change collatzStep (collatzStep (2*visitor q))=_
    rwa [show collatzStep (2*visitor q)=visitor q by simp [collatzStep]]
  simp [oddMoves,oddUpdate,collatzStep,odd]
  omega

theorem senders (digits : base q%3^d≤1) :
    (p<base q ∧ (collatzStep^[j]) p=2*mark q ∧ oddMoves p j≤4+d) ↔
    (p=visitor q ∧ j=1) ∨ (p=2*visitor q ∧ j=2) := senders_for (ten digits p)

end CollatzMarks.PairArrival
