import CollatzMarks.Cluster.Companion
import CollatzMarks.Shift.Filtering

/-! Apply the grouped clocks to the surviving single-even transfer.
The minimum is taken again after every jump, with no uniform bound. -/
namespace CollatzMarks.Cluster
open Roll RunPair
open private unsettled from CollatzMarks.Trade

/-- This form adds only the four new entry tests to the two already
included in Front.retained. -/
def enough (q r : ℕ) : Prop :=
  ((q%64=60 ∨ q%128=35 ∨ q%128=103) → 9≤r) ∧ (q%128=64 → 11≤r)
instance (q r : ℕ) : Decidable (enough q r) := by unfold enough;infer_instance

theorem necessary {n q r : ℕ} (fail : LeastUnitFailure n) (src : Origin.Source q n r) :
    enough q r := by
  have h (i : Fin 6) (a : ℕ) (eq : q=(Wide.shape i).start a) : Bridge.ceiling i < r := by
    subst q
    exact lt_of_not_ge (fun small => unsettled fail (Bridge.discharge src small))
  constructor
  · rintro (c|e|f)
    · exact h 2 (q/64) (by norm_num [Wide.shape,Wide.Shape.start];omega)
    · exact h 4 (q/128) (by norm_num [Wide.shape,Wide.Shape.start];omega)
    · exact h 5 (q/128) (by norm_num [Wide.shape,Wide.Shape.start];omega)
  · intro d
    exact h 3 (q/128) (by norm_num [Wide.shape,Wide.Shape.start];omega)

def retained (d q : ℕ) :=
  ShiftPrice.kept d q ∧ Wide.guard q ∧ enough q (Exit.excess q)

theorem both {d q : ℕ} (h : retained d q) :
    ShiftPrice.kept d q ∧ Wide.retained d q := ⟨h.1,h.1.1,h.2.1⟩

theorem picked {n q : ℕ} (fail : LeastUnitFailure n) (same : Exit.start q=n)
    (live : ∀ d, Exit.Pass d q)
    (good : ReachesOne (right q)) (bad : ¬ReachesOne (left q)) (d : ℕ) :
    retained d q := by
  have code := Exit.read_source (live d)
  rw [same] at code
  have src := (Origin.exact_source ..).mp code
  exact ⟨ShiftPrice.needed fail same d (Front.necessary fail same live good bad d),
    Wide.necessary fail src,necessary fail src⟩

theorem transfer (depth : ℕ → ℕ) :
    CollatzTarget ↔ ∀ q, retained (depth q) q → ReachesOne (right q) → ReachesOne (left q) := by
  constructor
  · exact fun yes q _ _ => yes _ (by unfold left;omega)
  · intro check
    apply LeastUnitFailure.iff_none.mpr
    intro n fail
    obtain ⟨q,same,pass,yes,no⟩ := Exit.obstruction fail
    exact no (check _ (picked fail same pass yes no _) yes)

theorem jump_unit {x : ℕ} (unit : x%3≠0) : jump x%3≠0 := by
  rw [←clock]
  suffices ∀ i, (collatzStep^[i]) x%3≠0 from this _
  intro i
  induction i with
  | zero => exact unit
  | succ i ih =>
    rw [Function.iterate_succ_apply',collatzStep]
    simp only [Nat.even_iff]
    split <;> omega

theorem repeated (x k : ℕ) : Meet x ((jump^[k]) x) := by
  induction k with
  | zero => exact ⟨0,0,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ⟨_,0,clock _⟩

/-- At every depth the cheapest eligible sender is a genuine
meeting witness for the original start. Its clock may differ. -/
theorem witness {n w : ℕ} (e : jump n=w) (u : n%3≠0) (k : ℕ) :
    best ((jump^[k]) w)%3≠0 ∧ Meet n (best ((jump^[k]) w)) := by
  have unit : (jump^[k]) n%3≠0 := by
    induction k with
    | zero => exact u
    | succ j ih => rw [Function.iterate_succ_apply'];exact jump_unit ih
  have eq : jump ((jump^[k]) n)=(jump^[k]) w := by
    rw [←Function.iterate_succ_apply' jump k,Function.iterate_succ_apply,e]
  exact ⟨(best_unit eq unit).1,(repeated n k).trans (meet (eq.trans (best_jump _).symm))⟩

/-- A single open inequality on the combined domain. A drop can be
at any later grouped clock, and the preimage may be off the orbit. -/
theorem descent (depth : ℕ → ℕ) :
    CollatzTarget ↔ ∀ q, retained (depth q) q →
      ∃ k, best ((jump^[k]) (27*q+20)) < Exit.start q := by
  constructor
  · intro all q ok
    obtain ⟨k,h⟩ := (target _).mp (all (27*q+20) (by omega))
    have big : 4478976 < Exit.start q := (both ok).2.1.1.1.2.1
    exact ⟨k,by rw [h,show best 2=1 by decide +kernel];omega⟩
  · intro check
    apply LeastUnitFailure.iff_none.mpr
    intro n fail
    obtain ⟨q,same,pass,yes,no⟩ := Exit.obstruction fail
    obtain ⟨k,lt⟩ := check _ (picked fail same pass yes no _)
    rw [same] at lt
    have dec := Exit.read_source (pass 0)
    rw [same] at dec
    obtain ⟨eq,u,_⟩ := price ((Origin.exact_source ..).mp dec)
    obtain ⟨unit,m⟩ := witness eq u k
    exact fail.no_meeting lt unit m

end CollatzMarks.Cluster
