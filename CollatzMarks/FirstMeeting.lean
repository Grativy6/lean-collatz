import CollatzMarks.Shortcut
import Mathlib.Tactic.FinCases

/-! The first possible meeting at the initial member of the 236201 progression.
We exclude one state on the forward orbit from every smaller checkpoint's
entire trajectory, including its periodic tail. -/

namespace CollatzMarks.Reverse

/-- Check a finite segment up to 1 or a strictly smaller checkpoint,
rejecting a visit to the target even at the stopping point. -/
private def avoidsUntilDrop (target bound : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x =>
    if x == target then false
    else if x == 1 || (x < bound && x % 12 == 5) then true
    else avoidsUntilDrop target bound fuel (if x % 2 == 0 then x / 2 else 3 * x + 1)

theorem loop_avoids {z : ℕ} (hz : 4 < z) (i : ℕ) : (collatzStep^[i]) 1 ≠ z := by
  have ht : (collatzStep^[i]) 1 = 1 ∨ (collatzStep^[i]) 1 = 4 ∨ (collatzStep^[i]) 1 = 2 := by
    induction i with
    | zero => exact .inl rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h|h|h <;> rw [h] <;> simp [one_cycle.1,one_cycle.2.1,one_cycle.2.2]
  omega

private theorem avoidsUntilDrop_sound {z bound fuel x : ℕ} (hz : 4 < z)
    (lower : ∀ p < bound, p % 12 = 5 → ∀ j, (collatzStep^[j]) p ≠ z)
    (h : avoidsUntilDrop z bound fuel x = true) :
    ∀ j, (collatzStep^[j]) x ≠ z := by
  induction fuel generalizing x with
  | zero => simp [avoidsUntilDrop] at h
  | succ k ih =>
    simp only [avoidsUntilDrop, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · contradiction
    next hne =>
      split at h
      · next hit =>
        rcases hit with rfl | ⟨hlt, hp⟩
        · exact loop_avoids hz
        · exact lower x hlt hp
      · intro j
        cases j with
        | zero => exact hne
        | succ j =>
          rw [Function.iterate_succ_apply]
          apply ih _ j
          simpa only [collatzStep, Nat.even_iff] using h

/-- 81 blocks of 243 indices, exactly the 19,683 checkpoints strictly
below 236201. The fuel bounds the certificate for each descent only. -/
private def checkRow (i : ℕ) : Bool :=
  (List.range 243).all fun j ↦
    let p := 5 + 12 * (243 * i + j)
    avoidsUntilDrop 50504 p 213 p

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem rows (i : Fin 81) : checkRow i.val = true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem smaller_avoid_50504 (p : ℕ) (hlt : p < 236201) (hp : p % 12 = 5) :
    ∀ j, (collatzStep^[j]) p ≠ 50504 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    let k := p / 12
    have hk : k < 19683 := by dsimp [k]; omega
    have hrow : checkRow (k / 243) = true := rows ⟨_,by omega⟩
    have hcheck := List.all_eq_true.mp hrow (k%243) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have he : 5 + 12 * (243 * (k/243) + (k%243)) = p := by dsimp [k]; omega
    dsimp only at hcheck
    rw [he] at hcheck
    exact avoidsUntilDrop_sound (by decide) (fun m hm h5 ↦ ih m hm (hm.trans hlt) h5) hcheck

/-- Forty-two forward steps are necessary at 236201, even allowing the
smaller checkpoint arbitrarily many ordinary steps. -/
theorem first_possible_meeting :
    (∀ i < 42, ∀ p < 236201, p % 12 = 5 → ∀ j : ℕ,
      (collatzStep^[i]) 236201 ≠ (collatzStep^[j]) p) ∧
    (collatzStep^[42]) 236201 = 25252 ∧ (collatzStep^[1]) 8417 = 25252 ∧
    8417 < 236201 ∧ 8417 % 12 = 5 := by
  refine ⟨?_,by decide +kernel⟩
  intro i hi p hl hp j e
  apply smaller_avoid_50504 p hl hp (41-i+j)
  rw [Function.iterate_add_apply, ← e, ← Function.iterate_add_apply, show 41-i+i=41 by omega]
  decide +kernel

/-- The original start is ruled out as the least failure by this meeting.
The exclusion uses a checkpoint in the other direction from a direct ancestor. -/
theorem first_start_excluded : ¬LeastFailingReturn 236201 := by
  intro h
  obtain ⟨_, hn, hp, hl, h5⟩ := first_possible_meeting
  exact h.no_smaller_meeting hl h5 ⟨42,1,hn.trans hp.symm⟩

/-- In particular, reversing directly from every start in this home to a
smaller checkpoint is impossible, even without any cap on reverse moves. -/
theorem direct_reversal_fails :
    ¬(∀ k : ℕ, ∃ p < 236201 + 4478976*k, p%12=5 ∧ Visits p (236201 + 4478976*k)) := by
  intro h
  obtain ⟨p,hl,hp,j,hj⟩ := h 0
  exact first_possible_meeting.1 0 (by decide) p hl hp j hj.symm

end CollatzMarks.Reverse
