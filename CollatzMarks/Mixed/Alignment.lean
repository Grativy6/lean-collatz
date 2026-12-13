import CollatzMarks.Mixed.Phase
import CollatzMarks.Mixed.Stitch

/-! Following a live switch on the two clocks together. The two
possible unequal phases have disjoint input and output tests.
Consequently two consecutive live switches collapse at the same
shortcut clocks, even across a forward and backward meeting. -/
namespace CollatzMarks.Phase
open Stitch

/-- A live switch from x to 3x+2, observed after equally many shortcuts.
In the middle phase the left trajectory has just halved its first
even value. One more shortcut brings the two readings together. -/
inductive Pair : ℕ → ℕ → Prop
  | same (x : ℕ) : Pair x x
  | run (x : ℕ) (phase : Single x) (entry : x%2=1 ∨ x%3=2) : Pair x (3*x+2)
  | last (x : ℕ) (odd : x%2=1) (digit : x%3=1) : Pair x (3*x+1)

variable {x y z : ℕ} {c : Clocks}

theorem Pair.step (p : Pair x y) : Pair (shortcut x) (shortcut y) := by
  cases p with
  | same => exact .same _
  | run phase entry =>
    by_cases parity : x%2=1
    · have odd : (3*x+2)%2≠0 := by omega
      have h := (Incoming.turn parity).1
      have next : shortcut (3*x+2)=3*shortcut x+2 := by
        conv_lhs => rw [shortcut,if_neg odd]
        omega
      rw [next]
      exact .run _ ((single_inverse h.symm).mp phase) (.inr (Incoming.turn parity).2.2)
    obtain ⟨u,rfl⟩ : ∃ u, x=2*u := ⟨x/2,by omega⟩
    have odd := single_even.mp phase
    rw [shortcut,if_pos (by omega),shortcut,if_pos (by omega),
      show 2*u/2=u by omega,show (3*(2*u)+2)/2=3*u+1 by omega]
    exact .last u odd (by omega)
  | last odd _ =>
    rw [shortcut,if_neg (by omega),shortcut,if_pos (by omega)]
    exact .same _

theorem along (live : Live x) (i : ℕ) :
    Pair ((shortcut^[i]) x) ((shortcut^[i]) (3*x+2)) := by
  induction i with
  | zero => exact .run x live.2 (.inl live.1)
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ih.step

/-- Two unequal links cannot be consecutive. -/
theorem Pair.disjoint (a : Pair x y) (b : Pair y z) : x=y ∨ y=z := by
  cases a with
  | same => exact .inl rfl
  | run phase _ =>
    have cold : ¬Single (3*x+2) := fun h => (switch_flips x).mp h phase
    cases b with
    | same => exact .inr rfl
    | run next _ => exact (cold next).elim
    | last => omega
  | last =>
    cases b with
    | same => exact .inr rfl
    | run => omega
    | last => omega

/-- Delete either the first or the second live switch. The two clocks
certifying the intermediate equality are unchanged. -/
theorem same_clocks (left : Live x) (right : Live y)
    (meet : Shows shortcut (3*x+2) y c) :
    Shows shortcut x y c ∨ Shows shortcut (3*x+2) (3*y+2) c := by
  have next := along right c.2
  unfold Shows at *
  rw [←meet] at next ⊢
  exact (along left c.1).disjoint next

end CollatzMarks.Phase
