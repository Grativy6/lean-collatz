import CollatzMarks.ReverseTwins
import Mathlib.Tactic.FinCases

/-!
Room A, 11 December 2026. The first meeting at home 1. A tile carries all
starts b + s*t and their current values x + d*t. Splitting the parameter
before a halving preserves the current residue modulo twelve. The checker
combines the interval idea in CollatzMarks.Interval with the stopping
condition of CollatzMarks.Reverse.first_possible_meeting.
-/

namespace CollatzMarks.Reverse.RoomA

private abbrev limit : ℕ := 4715177
private abbrev forbidden : ℕ := 5741890

private def Safe (x : ℕ) : Prop := ∀ j : ℕ, (collatzStep^[j]) x ≠ forbidden

private def Lower (p : ℕ) : Prop := ∀ q < p, q % 12 = 5 → Safe q

private theorem prepend {x : ℕ} (hx : x ≠ forbidden) (h : Safe (collatzStep x)) : Safe x := by
  intro j
  cases j with
  | zero => exact hx
  | succ j => rw [Function.iterate_succ_apply]; exact h j

/-- At a single start, check the intermediate value of each two-step shortcut as well. -/
private def scalar (bound : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, x =>
    if x == 1 || (x < bound && x % 12 == 5) then true
    else if x == forbidden || x == 1913963 then false
    else scalar bound fuel (if x % 2 == 0 then x/2 else (3*x+1)/2)

private theorem scalar_sound {p fuel x : ℕ}
    (lower : Lower p) (ok : scalar p fuel x = true) : Safe x := by
  induction fuel generalizing x with
  | zero => simp [scalar] at ok
  | succ fuel ih =>
    simp only [scalar, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    split at ok
    · next stop =>
      rcases stop with rfl | ⟨lt,mark⟩
      · exact loop_avoids (by decide : 4 < forbidden)
      · exact lower x lt mark
    next running =>
      split at ok
      · contradiction
      next clear =>
        apply prepend (show x ≠ forbidden from fun e ↦ clear (.inl e))
        by_cases even : x % 2 = 0
        · simpa only [collatzStep, Nat.even_iff, even, if_true] using ih ok
        · have eh : (3*x+1)%2 = 0 := by omega
          rw [collatzStep, if_neg (by simpa [Nat.even_iff] using even)]
          apply prepend (by unfold forbidden; omega)
          simpa only [collatzStep, Nat.even_iff, eh, if_true, if_neg even] using ih ok

/-- If a tile passes this test, its current line misses the forbidden point
throughout the original start interval. -/
private def hit (b s x d : ℕ) : Bool :=
  x % 12 == 10 && x ≤ forbidden && (forbidden-x) % d == 0 &&
    b + s*((forbidden-x)/d) < limit

private theorem safe_line {b s x d t : ℕ} (positive : 0 < d) (hd : d%12=0)
    (small : b + s*t < limit) (clear : hit b s x d ≠ true) :
    x + d*t ≠ forbidden := by
  intro he
  have diff : forbidden - x = d*t := by omega
  have dm : d*t%12=0 := by rw [Nat.mul_mod, hd]; simp
  have hx : x%12=10 := by unfold forbidden at he; omega
  have le : x ≤ forbidden := by omega
  apply clear
  simp only [hit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rw [diff, Nat.mul_div_cancel_left _ positive]
  exact ⟨⟨⟨hx,le⟩,Nat.mul_mod_right _ _⟩,small⟩

private def tile : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel+1, b, s, x, d =>
    if limit ≤ b then true
    else if x < b && d ≤ s && x % 12 == 5 then true
    else if limit ≤ b+s then scalar b 214 x
    else if hit b s x d then false
    else if x % 2 == 1 then tile fuel b s (3*x+1) (3*d)
    else if d % 24 == 0 then tile fuel b s (x/2) (d/2)
    else tile fuel b (2*s) (x/2) d && tile fuel (b+s) (2*s) ((x+d)/2) d

private theorem even_step {x y : ℕ} (e : x%2=0) (eq : x/2=y) : collatzStep x = y := by
  simpa only [collatzStep, Nat.even_iff, e, if_true] using eq

private theorem tile_sound {fuel b s x d t : ℕ} (ok : tile fuel b s x d = true)
    (positive : 0 < d) (hd : d%12=0) (small : b + s*t < limit)
    (lower : Lower (b+s*t)) : Safe (x+d*t) := by
  induction fuel generalizing b s x d t with
  | zero => simp [tile] at ok
  | succ fuel ih =>
    have dm : d*t%12=0 := by rw [Nat.mul_mod, hd]; simp
    simp only [tile, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    split at ok
    · omega
    split at ok
    · next drop =>
      have := Nat.mul_le_mul_right t drop.1.2
      exact lower _ (by omega) (by omega)
    split at ok
    · next last =>
      have ht : t=0 := by
        by_contra h
        have := Nat.le_mul_of_pos_right s (show 0<t by omega)
        omega
      subst t
      simpa using scalar_sound (by simpa using lower : Lower b) ok
    split at ok
    · contradiction
    next clear =>
      apply prepend (safe_line positive hd small clear)
      split at ok
      · next odd =>
        have eo : ¬ Even (x+d*t) := by rw [Nat.even_iff]; omega
        rw [collatzStep,if_neg eo,show 3*(x+d*t)+1=3*x+1+3*d*t by ring]
        exact ih ok (by omega) (by omega) small lower
      split at ok
      · next full =>
        have half : d = 2*(d/2) := by omega
        have ht : d*t = 2*((d/2)*t) := by rw [← Nat.mul_assoc, ← half]
        rw [even_step (y:=x/2+(d/2)*t) (by omega) (by omega)]
        exact ih ok (by omega) (by omega) small lower
      rw [Bool.and_eq_true] at ok
      obtain ⟨u,hu|hu⟩ : ∃ u, t=2*u ∨ t=2*u+1 := ⟨t/2,by omega⟩
      · subst t
        rw [show d*(2*u)=2*(d*u) by ring,even_step (y:=x/2+d*u) (by omega) (by omega)]
        rw [show b+s*(2*u)=b+2*s*u by ring] at small lower
        exact ih ok.1 positive hd small lower
      · subst t
        rw [show d*(2*u+1)=2*(d*u)+d by ring,even_step (y:=(x+d)/2+d*u) (by omega) (by omega)]
        rw [show b+s*(2*u+1)=b+s+2*s*u by ring] at small lower
        exact ih ok.2 positive hd small lower

private def block (b : ℕ) : Bool := tile 38 (5+12*b) (12*256) (5+12*b) (12*256)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem checked (b : Fin 256) : block b.val = true := by
  fin_cases b <;> as_aux_lemma => decide +kernel

private theorem avoid_forbidden (p : ℕ) : p < limit → p%12=5 → Safe p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro small mark
    let j := p/12
    let b := j%256
    let t := j/256
    have split : p = 5+12*b+12*256*t := by dsimp [b,t,j]; omega
    have lower : Lower p := fun q hq mq ↦ ih q hq (hq.trans small) mq
    rw [split] at small lower ⊢
    exact tile_sound (checked ⟨b, Nat.mod_lt _ (by decide)⟩) (by decide) (by decide) small lower

/-- The second member cannot meet a smaller checkpoint at any of its first 55 states.
At forward time 55 it actually lands on a smaller checkpoint. -/
theorem first_meeting_one :
    (∀ i < 55, ∀ p < home 1, p % 12 = 5 → ∀ j : ℕ,
      (collatzStep^[i]) (home 1) ≠ (collatzStep^[j]) p) ∧
    (collatzStep^[55]) (home 1) = 2870945 ∧ 2870945 < home 1 ∧ 2870945 % 12 = 5 := by
  refine ⟨?_, by decide +kernel⟩
  intro i hi p hp mark j he
  apply avoid_forbidden p hp mark (54-i+j)
  rw [Function.iterate_add_apply, ← he, ← Function.iterate_add_apply, show 54-i+i=54 by omega]
  decide +kernel

theorem no_ancestor_one : ¬ HasAncestor (home 1) := by
  rintro ⟨p,lt,mark,j,he⟩
  exact first_meeting_one.1 0 (by decide) p lt mark j he.symm

theorem first_positive_excluded : ¬ LeastFailingReturn (home 1) := by
  intro h
  obtain ⟨_, he, lt, mark⟩ := first_meeting_one
  exact h.no_smaller_meeting lt mark ⟨55,0,he⟩

#print axioms first_meeting_one
#print axioms no_ancestor_one
#print axioms first_positive_excluded

end CollatzMarks.Reverse.RoomA
