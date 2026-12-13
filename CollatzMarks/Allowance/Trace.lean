import CollatzMarks.Side.Checked

/-! The one extra clock reading required when the odd budget grows.
    The walk stops at the closed set {1,2}. -/
namespace CollatzMarks.Allowance
open Thin
open private safe from CollatzMarks.Side.Trace
variable {p f z j : ℕ}

def allowed (p j z : ℕ) : Prop :=
  z < 675679 ∧ z ≠ 225259 ∧ z ≠ 225260 ∧
    (z = 75086 → p = 9257 ∧ j = 16)

instance : Decidable (allowed p j z) := by unfold allowed; infer_instance

def walk (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, x => decide (0 < x ∧ x ≤ 2)
  | n+1, i, x => if x ≤ 2 then decide (0 < x) else
      decide (allowed p i x) && walk p n (i+1) (shortcut x)

theorem walk_sound (ok : walk p f j z = true) (i : ℕ) :
    allowed p (j+i) ((shortcut^[i]) z) := by
  induction f generalizing j z i with
  | zero =>
    have := safe (of_decide_eq_true ok) i
    unfold allowed; omega
  | succ f ih =>
    rw [walk] at ok
    split at ok
    · next le =>
      have := safe ⟨of_decide_eq_true ok, le⟩ i
      unfold allowed; omega
    rw [Bool.and_eq_true, decide_eq_true_eq] at ok
    cases i with
    | zero => exact ok.1
    | succ i =>
      rw [Function.iterate_succ_apply, show j+(i+1)=j+1+i by omega]
      exact ih ok.2 i

def block (b : ℕ) :=
  (List.range 50).all fun i =>
    let p := 5+12*(50*b+i)
    decide (13181 < p) || walk p 170 0 p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
set_option Elab.async false in
theorem checked (b : Fin 22) : block b.val = true := by
  fin_cases b <;> as_aux_lemma => decide +kernel

theorem trace (low : p ≤ 13181) (rem : p%12 = 5) (j : ℕ) :
    allowed p j ((shortcut^[j]) p) := by
  let b : Fin 22 := ⟨p/600, by omega⟩
  have h := List.all_eq_true.mp (checked b) (p/12%50) (List.mem_range.mpr (by omega))
  have eq : 5+12*(50*b.val+p/12%50)=p := by unfold b; dsimp; omega
  dsimp only at h
  rw [eq, Bool.or_eq_true, decide_eq_true_eq] at h
  simpa only [Nat.zero_add] using walk_sound (h.resolve_left (by omega)) j

end CollatzMarks.Allowance
