import CollatzMarks.VisitRay.Read

/-! With no extra odd updates, a checkpoint-only residue reader
works through tick five. Exactly one exception is necessary at six. -/
namespace CollatzMarks.VisitRay
open Reverse
variable {n d i : ℕ}

/-- An eventually periodic candidate needs just the initial window
and one period of comparisons. -/
theorem extend (P : ℕ → Prop) (repeat_after : ∀ x, period d i*bound d i < x →
    (P (x+period d i) ↔ P x))
    (first : ∀ x ∈ List.range (period d i*(bound d i+1)/12),
      read (5+12*x) d i=true ↔ P (5+12*x)) (mark : n%12=5) :
    By n d i ↔ P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hp : 0<period d i := by unfold period; positivity
    have mult : 12 ∣ period d i := dvd_mul_of_dvd_right (dvd_mul_right ..) _
    by_cases small : n ≤ period d i*(bound d i+1)
    · have div : 12 ∣ period d i*(bound d i+1) := dvd_mul_of_dvd_left mult _
      have m := Nat.dvd_iff_mod_eq_zero.mp div
      have test := first (n/12) (List.mem_range.mpr (by omega))
      rwa [show 5+12*(n/12)=n by omega,read_iff] at test
    rw [Nat.mul_succ] at small
    let x := n-period d i
    have high : period d i*bound d i < x := by unfold x;omega
    have h : x+period d i=n := by unfold x;omega
    have hx : x%12=5 := by rw [←h,Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp mult] at mark;omega
    have step := (periodic high).trans ((ih x (by omega) hx).trans (repeat_after x high).symm)
    rwa [h] at step

def sixResidues : List ℕ := [5,29,53,77,101,173,197,221,269,293,365]

def answer (n i : ℕ) :=
  if i=6 then n≠5 ∧ n%384 ∈ sixResidues else 4 ≤ i ∧ n%96=77

instance (n i : ℕ) : Decidable (answer n i) := by unfold answer;split <;> infer_instance

set_option maxHeartbeats 800000 in
private theorem initial : ∀ i ∈ List.range 7,
    ∀ x ∈ List.range (period 0 i*(bound 0 i+1)/12),
      read (5+12*x) 0 i=true ↔ answer (5+12*x) i := by decide +kernel

theorem six_iff (mark : n%12=5) (early : i≤6) : By n 0 i ↔ answer n i := by
  apply extend (fun x => answer x i) _ (initial i (List.mem_range.mpr (by omega))) mark
  intro x h
  interval_cases i <;> norm_num [period,bound,answer] at * <;> try omega
  rw [show (x+768)%384=x%384 by omega]
  simp [show x+768≠5 by omega,show x≠5 by omega]

end CollatzMarks.VisitRay
