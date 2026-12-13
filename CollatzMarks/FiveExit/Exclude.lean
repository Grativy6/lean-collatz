import CollatzMarks.FiveExit.Digit

/-! A direct check for the open example in the previous reader.
The fuel bounds just the branching calculation. Each successful
leaf excludes every remaining ordinary clock. -/
namespace CollatzMarks.FiveExit
open Entrance Reverse
open private weight_le budget_growth from CollatzMarks.MovingWindow

def exclude (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,y,d => decide (n≤y ∧ (y%3=0 ∨ 3^d*n < 2^d*Reverse.weight y))
  | f+1,y,d => decide (n≤y) &&
      (decide (y%3=0 ∨ 3^d*n < 2^d*Reverse.weight y) ||
       (exclude n f (2*y) d && (y%6 != 4 || d == 0 || exclude n f (y/3) (d-1))))

variable {p n j f y d : ℕ}

private theorem stop (high : n≤y)
    (either : y%3=0 ∨ 3^d*n < 2^d*Reverse.weight y) (small : p<n)
    (hit : (collatzStep^[j]) p=y) (bill : oddMoves p j≤d) : False := by
  rcases either with div|price
  · exact Halving.no_start (Nat.dvd_of_mod_eq_zero div) high small hit
  have bound := budget_growth bill
  rw [hit] at bound
  exact price.not_ge (bound.trans (Nat.mul_le_mul_left _ ((weight_le p).trans small)))

theorem excludes (ok : exclude n f y d=true) : ¬Sender n y d := by
  induction f generalizing y d with
  | zero =>
    rw [exclude,decide_eq_true_eq] at ok
    rintro ⟨p,_,lt,j,hit,bill⟩
    exact stop ok.1 ok.2 lt hit bill
  | succ f ih =>
    simp only [exclude,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      bne_iff_ne,beq_iff_eq] at ok
    obtain ⟨high,either|⟨even,odd⟩⟩ := ok
    · rintro ⟨p,_,lt,j,hit,bill⟩
      exact stop high either lt hit bill
    rintro ⟨p,pos,lt,j,hit,bill⟩
    obtain _|j := j
    · rw [Function.iterate_zero_apply] at hit;omega
    rw [Function.iterate_succ_apply',collatzStep] at hit
    rw [oddMoves,oddUpdate] at bill
    split at hit
    · rename_i parity;rw [Nat.even_iff] at parity
      exact ih even ⟨p,pos,lt,j,by omega,by omega⟩
    rename_i parity;rw [Nat.even_iff] at parity
    rw [if_neg parity] at bill
    rcases odd with bad|back
    · omega
    exact ih back ⟨p,pos,lt,j,by omega,by omega⟩

end CollatzMarks.FiveExit
