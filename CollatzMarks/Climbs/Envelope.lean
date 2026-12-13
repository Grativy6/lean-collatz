import CollatzMarks.MinusFive.Bridge

/-! Count halving ticks and odd ticks separately after an
initial climb. An even start lets us group an odd tick with the
halving immediately before it. -/
namespace CollatzMarks.Climbs
open Reverse

structure Tail (P y g b : ℕ) : Prop where
  pairs : b≤g
  floor : 3^b*P≤2^g*y+1
  upper : 2^g*(y+2)≤3^b*(P+2*2^(g-b))

variable {P x y z b g t : ℕ}

theorem Tail.half (old : Tail P x g b) (step : x=2*y) :
    Tail P y (g+1) b := by
  have hi := old.upper
  have low := old.floor
  have len := old.pairs
  have grow : 2^g≤3^b*2^(g-b) := calc
    _ = 2^b*2^(g-b) := by rw [←pow_add,Nat.add_sub_of_le len]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  subst x
  refine ⟨by omega,?_,?_⟩
  · rwa [pow_succ,Nat.mul_assoc]
  rw [show g+1-b=g-b+1 by omega,pow_succ 2 g,pow_succ 2 (g-b)]
  rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_add (3^b),Nat.mul_left_comm (3^b) 2] at hi
  rw [Nat.mul_add,Nat.mul_add (3^b),Nat.mul_left_comm (3^b) 2,←Nat.mul_assoc (3^b)]
  omega

theorem Tail.pair (old : Tail P x g b) (step : x=2*y) :
    Tail P (3*y+1) (g+1) (b+1) := by
  have lo := old.floor
  have hi := old.upper
  have len := old.pairs
  subst x
  refine ⟨by omega,?_,?_⟩
  · rw [pow_succ' 3,pow_succ 2,Nat.mul_assoc 3,Nat.mul_add,Nat.mul_right_comm,
      Nat.mul_left_comm _ 3]
    have := Nat.two_pow_pos g
    rw [Nat.mul_left_comm (2^g) 2] at lo
    omega
  rw [Nat.add_sub_add_right,pow_succ' 3,Nat.mul_assoc]
  calc
    _ = 3*(2^g*(2*y+2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 3 hi

theorem envelope (even : x%2=0) (t : ℕ) :
    Tail (x+1) ((collatzStep^[t]) x) (t-oddMoves x t) (oddMoves x t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => constructor <;> simp [oddMoves]
    | succ t =>
      let y := (collatzStep^[t]) x
      rw [Function.iterate_succ_apply',oddMoves]
      by_cases par : y%2=0
      · rw [collatzStep,if_pos (Nat.even_iff.mpr par),oddUpdate,if_pos par,add_zero,
          show t.succ-oddMoves x t=t-oddMoves x t+1 by have := Mirror.moves_le x t;omega]
        exact (ih t (by omega)).half (by change y=2*(y/2);omega)
      have live : t≠0 := by rintro rfl;exact par even
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero live
      obtain ⟨step,fee⟩ := Spare.previous (by omega : y%2=1)
        (rfl : (collatzStep^[j+1]) x=y)
      rw [collatzStep,if_neg (mt Nat.even_iff.mp par),oddUpdate,if_neg par,←fee,
        show j.succ.succ-(oddMoves x j+1)=j-oddMoves x j+1 by have := Mirror.moves_le x j;omega]
      exact (ih j (by omega)).pair step

end CollatzMarks.Climbs
