import CollatzMarks.Shortcut
import Mathlib.Tactic.FinCases

/-! Does any smaller positive integer ever reach 496150 at a SHORTCUT
clock? A first-descent check with strong induction handles every
time, including any later return after the segment. The proof is
intentionally about shortcuts. The ordinary map admits a smaller
one-step predecessor. -/
namespace CollatzMarks.JumpBarrier

def clear (x : ℕ) := ∀ j : ℕ, (shortcut^[j]) x≠496150

def segment (p : ℕ) : ℕ → ℕ → Bool
  | 0,x => decide (x<p)
  | d+1,x => decide (x<p) || (x != 496150 && segment p d (shortcut x))

/-- Group adjacent residues into a balanced binary tree so that a
kernel proof never needs a list of every earlier starting number. -/
def cover : ℕ → ℕ → Bool
  | 0,b =>
    let p := 4*b+3
    decide (244735≤p ∨ p%3=2) || segment p 135 p
  | d+1,b => cover d b && cover d (b+2^d)

variable {x p d : ℕ}

private theorem next (miss : x≠496150) (rest : clear (shortcut x)) : clear x := by
  intro j
  cases j with
  | zero => exact miss
  | succ j => rw [Function.iterate_succ_apply];exact rest j

private theorem descend (earlier : ∀ u<p, clear u) (ok : segment p d x=true) : clear x := by
  induction d generalizing x with
  | zero => exact earlier x (of_decide_eq_true ok)
  | succ d ih =>
    rw [segment,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,bne_iff_ne] at ok
    rcases ok with lt|⟨miss,g⟩
    · exact earlier x lt
    exact next miss (ih g)

private theorem inside {b i : ℕ} (pass : cover d b=true) (lo : b≤i) (hi : i<b+2^d) :
    cover 0 i=true := by
  induction d generalizing b with
  | zero =>
    rw [show i=b by rw [pow_zero] at hi;omega]
    exact pass
  | succ d ih =>
    rw [cover,Bool.and_eq_true] at pass
    rw [pow_succ] at hi
    by_cases left : i<b+2^d
    · exact ih pass.1 lo left
    exact ih pass.2 (by omega) (by omega)

private theorem tiny (bound : x≤2) : clear x := by
  intro j
  suffices (shortcut^[j]) x≤2 by omega
  induction j with
  | zero => exact bound
  | succ j ih =>
    rw [Function.iterate_succ_apply',shortcut]
    split <;> omega

/-- Even starts and 1 modulo 4 fall immediately. A start congruent
to 2 modulo 3 has a smaller odd predecessor. -/
theorem from_blocks (checked : ∀ i : Fin 60, cover 10 (1024*i.val)=true)
    (lt : x<244735) : clear x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have earlier (u : ℕ) (small : u<x) : clear u := ih u small (by omega)
    by_cases low : x≤2
    · exact tiny low
    by_cases even : x%2=0
    · exact next (by omega) (earlier _ (by rw [shortcut,if_pos even];omega))
    by_cases rem : x%4=1
    · have first : shortcut x=(3*x+1)/2 := if_neg even
      exact next (by omega) (next (by omega) (earlier _ (by
        rw [first,shortcut,if_pos (by omega)];omega)))
    by_cases trit : x%3=2
    · have prev : shortcut ((2*x-1)/3)=x := by
        rw [shortcut,if_neg (by omega)];omega
      intro j
      have old := earlier ((2*x-1)/3) (by omega) (j+1)
      rwa [Function.iterate_succ_apply,prev] at old
    let i := x/4
    let k : Fin 60 := ⟨i/1024,by unfold i;omega⟩
    have h := inside (i:=i) (checked k) (by unfold k;simp;omega)
      (by unfold k;norm_num;omega)
    have eq : 4*i+3=x := by unfold i;omega
    simp only [cover,eq,Bool.or_eq_true,decide_eq_true_eq] at h
    exact descend earlier (h.resolve_left (by omega))

end CollatzMarks.JumpBarrier
