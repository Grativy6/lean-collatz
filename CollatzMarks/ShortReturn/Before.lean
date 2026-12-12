import CollatzMarks.ShortReturn.Lines

/-! Two-point tests adapted from Room A's grouped-clock/Saving.lean. -/
namespace CollatzMarks.ShortReturn
open Cluster Cluster.Repeated

private def stands (x x' y y' : ℕ) :=
  compatible y y' ∧ x≤least y ∧ x'-x≤least y'-least y
private instance (x x' y y') : Decidable (stands x x' y y') := by unfold stands;infer_instance

private theorem stands_le {x x' y y' : ℕ} (low : y≤y') (test : stands x x' y y') (t : ℕ) :
    line x x' t ≤ best (line y y' t) := by
  apply le_trans _ (lower (best_jump _))
  rw [(least_line low test.1 t).2]
  exact line_le _ test.2.1 test.2.2

private def turns (y y' : ℕ) :=
  gate y≤gate y' ∧ gate y%9=2 ∧ gate y'%9=2 ∧
  jump (gate y)=y ∧ jump (gate y')=y' ∧ index (gate y)=index (gate y')
private instance (y y') : Decidable (turns y y') := by unfold turns;infer_instance

private theorem turn_eq {y y' : ℕ} (h : turns y y') (t : ℕ) :
    gate (line y y' t)=line (gate y) (gate y') t := by
  obtain ⟨le,a,b,u,v,idx⟩ := h
  have step' := (step le idx t).2.1
  rw [u,v] at step'
  apply high_eq step'
  have dv : 9∣gate y'-gate y := by omega
  have m := dvd_mul_of_dvd_left dv t
  unfold line
  omega

/-- In the first progression the odd predecessor of the shared even
state is small. In the second it is already too large. -/
inductive Family where
  | small
  | large

def groups : Family → ℕ | .small => 7 | .large => 9
def time : Family → ℕ | .small => 40 | .large => 50
def base : Family → ℕ | .small => 33886473319 | .large => 1159838334055
def nextBase : Family → ℕ | .small => 180653558887 | .large => 10552931810407
def input (f : Family) (t : ℕ) := line (base f) (nextBase f) t

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

theorem before (f : Family) (t j : ℕ) (pos : 1≤j) (cap : j<groups f) :
    input f t ≤ pick (arrival j (input f t)) := by
  let x := base f
  let y := nextBase f
  let u := arrival j x
  let v := arrival j y
  have bench : x≤y ∧ aligned j x y=true ∧ stands x y u v ∧ turns u v ∧
      stands x y (gate u) (gate v) := by
    unfold u v x y
    cases f <;> simp only [groups] at cap <;> interval_cases j <;> decide +kernel
  obtain ⟨low,align,first,go,last⟩ := bench
  obtain ⟨le,e,_⟩ := path low align t
  rw [input,e,pick,turn_eq go]
  exact le_min (stands_le le first _) (stands_le go.1 last _)

theorem guarded {w : ℕ} (res : w%27=17) : w≤pick w := by
  have le {x : ℕ} (e : jump x=w) : w≤x := by
    by_contra! small
    have := active e small
    omega
  rcases (minimum (by omega : w%3≠0)).1 with h|h
  · exact le h
  apply le_trans (le h)
  by_contra! drop
  have r := active rfl drop
  have cap : rank w≤1 := by
    by_contra! high
    have div : 9 ∣ 4*w+1 := by
      rw [(factors w).1]
      exact (pow_dvd_pow 3 high).trans (dvd_mul_right _ _)
    omega
  have slot := middle_slot h r
  have e := (at_zero _ _).mp ⟨h,by omega⟩
  omega

theorem elapsed (f : Family) (t : ℕ) :
    2*groups f+delay (groups f) (input f t)=time f+1 := by
  have e := path (x:=base f) (y:=nextBase f) (k:=groups f)
    (by cases f <;> decide) (by cases f <;> decide +kernel) t
  rw [input,e.2.2]
  cases f <;> decide +kernel

end CollatzMarks.ShortReturn
