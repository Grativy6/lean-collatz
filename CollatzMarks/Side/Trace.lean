import CollatzMarks.LocalFloor.Exit
import Mathlib.Tactic.FinCases

/-! Projecting a possible visitor onto the small progression leaves
two sets of narrow intervals. Test all 1,099 checkpoints up to 13,181.
Keep the possible contacts for separate arithmetic treatment. -/
namespace CollatzMarks.Side
variable {p z e j t : ℕ}

def clear (p j z : ℕ) : Prop :=
  z<927 ∨ j<2 ∨ (927<z ∧ z<2781) ∨ (2781<z ∧ z<8340) ∨ (8343<z ∧ z<25022) ∨
  (z=25028 ∧ p=13181 ∧ j=7) ∨ (25029<z ∧ z<75074) ∨
  z=75086 ∨ (75089<z ∧ z<225237) ∨ (225268<z ∧ z<675743)

instance : Decidable (clear p j z) := by unfold clear;infer_instance

def sweep (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,x => decide (0<x ∧ x≤2)
  | f+1,i,x => if x≤2 then decide (0<x) else
      decide (clear p i x) && sweep p f (i+1) (shortcut x)

private theorem safe (hz : 0<z ∧ z≤2) (j : ℕ) :
    0 < (shortcut^[j]) z ∧ (shortcut^[j]) z ≤ 2 := by
  induction j with
  | zero => exact hz
  | succ j ih =>
    rw [Function.iterate_succ_apply',shortcut];split <;> omega

theorem sweep_sound (ok : sweep p t j z=true) (i : ℕ) :
    clear p (j+i) ((shortcut^[i]) z) := by
  induction t generalizing j z i with
  | zero =>
    have := safe (of_decide_eq_true ok) i
    exact .inl (by omega)
  | succ t ih =>
    rw [sweep] at ok
    split at ok
    · next le =>
      have := safe ⟨of_decide_eq_true ok,le⟩ i
      exact .inl (by omega)
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    cases i with
    | zero => exact ok.1
    | succ i =>
      rw [Function.iterate_succ_apply,show j+(i+1)=j+1+i by omega]
      exact ih ok.2 i

def block (b : ℕ) :=
  (List.range 50).all fun i =>
    let p := 5+12*(50*b+i)
    decide (13181<p) || sweep p 170 0 p

theorem close (cert : ∀ b : Fin 22, block b.val=true)
    (low : p≤13181) (rem : p%12=5) (j : ℕ) :
    clear p j ((shortcut^[j]) p) := by
  let b : Fin 22 := ⟨p/600,by omega⟩
  have h := List.all_eq_true.mp (cert b) (p/12%50) (List.mem_range.mpr (by omega))
  have eq : 5+12*(50*b.val+p/12%50)=p := by unfold b;dsimp;omega
  dsimp only at h
  rw [eq,Bool.or_eq_true,decide_eq_true_eq] at h
  simpa only [Nat.zero_add] using sweep_sound (h.resolve_left (by omega)) j

def NearPower (c e z : ℕ) :=
  6561*(z+1)≤3^e*c*675807 ∧ 3^e*c*675807≤6561*(z+2^e)

private theorem high (h : 7≤e) : 6561*(675742+2^e)<3^e*9*675807 := by
  induction e,h using Nat.le_induction with
  | base => decide
  | succ e _ ih => rw [pow_succ,pow_succ];omega

theorem narrow {c : ℕ} (mode : c=27 ∨ c=9) (long : 2≤j) (hit : NearPower c e z)
    (ok : clear p j z) :
    (3^e*c=243 ∧ z=25028 ∧ p=13181 ∧ j=7) ∨
    (c=27 ∧ e=3 ∧ z=75086) ∨ (c=9 ∧ e=4 ∧ z=75086) ∨ (c=9 ∧ e=1 ∧ z=2780) := by
  unfold NearPower at hit
  unfold clear at ok
  by_cases ge : 7≤e
  · have := high ge
    rcases mode with rfl|rfl <;> omega
  have lt : e≤6 := by omega
  rcases mode with rfl|rfl <;> interval_cases e <;> norm_num at hit ⊢ <;> omega

end CollatzMarks.Side
