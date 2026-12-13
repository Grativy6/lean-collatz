import CollatzMarks.AfterTurn.Realize

/-! Bounds for an arbitrary incoming path, counted in ordinary steps.
They also apply when the terminal operation is an unpaired odd step. -/
namespace CollatzMarks.FirstCheckpoint

variable {p y d j : ℕ}

private theorem growth (d : ℕ) : 3*2^d≤3^(d+1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

theorem height (le : j≤2*d+2) (p : ℕ) :
    2^d*((collatzStep^[j]) p+1) ≤ 3^(d+1)*(p+1) := by
  induction j using Nat.strong_induction_on generalizing d p with
  | h n ih =>
    rcases n with _|j
    · rw [Function.iterate_zero_apply]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by decide : 2≤3) d).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ d)))
    by_cases even : p%2=0
    · rw [Function.iterate_succ_apply,collatzStep,if_pos (Nat.even_iff.mpr even)]
      exact (ih j (by omega) (by omega : j≤2*d+2) (p/2)).trans
        (Nat.mul_le_mul_left _ (by omega))
    have first : collatzStep p=3*p+1 := if_neg (by rwa [Nat.even_iff])
    cases j with
    | zero =>
      rw [Function.iterate_one,first]
      calc
        _ ≤ 2^d*(3*(p+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 3*2^d*(p+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (growth _)
    | succ j =>
      have pair : (collatzStep^[2]) p=(3*p+1)/2 := by
        change collatzStep (collatzStep p)=_
        rw [first,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
      rw [show j+1+1=j+2 by omega,Function.iterate_add_apply,pair]
      cases d with
      | zero =>
        have stop : j=0 := by omega
        rw [stop,Function.iterate_zero_apply]
        norm_num;omega
      | succ d =>
        have cap := ih j (by omega) (by omega : j≤2*d+2) ((3*p+1)/2)
        rw [pow_succ' 2,Nat.mul_assoc]
        calc
          _ ≤ 2*(3^(d+1)*((3*p+1)/2+1)) := Nat.mul_le_mul_left _ cap
          _ = _ := by rw [Nat.mul_left_comm,show 2*((3*p+1)/2+1)=3*(p+1) by omega,
            pow_succ 3 (d+1)];ring

/-- An endpoint divisible by three can only have even predecessors. -/
theorem trapped (res : y%3=0) (hit : (collatzStep^[j]) p=y) :
    y≤p ∧ p%3=0 := by
  induction j generalizing p with
  | zero => rw [Function.iterate_zero_apply] at hit;omega
  | succ j ih =>
    rw [Function.iterate_succ_apply,collatzStep] at hit
    split at hit
    · rename_i e
      rw [Nat.even_iff] at e
      obtain ⟨_,_⟩ := ih hit
      omega
    obtain ⟨_,_⟩ := ih hit
    omega

end CollatzMarks.FirstCheckpoint
