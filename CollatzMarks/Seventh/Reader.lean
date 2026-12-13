import CollatzMarks.Seventh.Fourteen
import CollatzMarks.VisitRay.Read
import CollatzMarks.VisitRay.Floor

/-! A small exact reader for a handful of surviving indices.
Prune with the old weighted-growth estimate before expanding branches.
The visitor clock is derived from the price and target deadline. -/
namespace CollatzMarks.Seventh
open Reverse VisitRay
open private budget_growth weight_le from CollatzMarks.MovingWindow
variable {n t y a : ℕ}

def plausible (n y a : ℕ) := decide (y%3≠0 ∧ 2^a * weight y ≤ 3^a*n)

theorem stays (ok : Allowed n t y a) : plausible n y a=true := by
  obtain ⟨p,lt,m,j,_,hit,fee⟩ := ok
  have nz := Fifth.unit (n:=n) (h:=a) (x:=y) ⟨p,lt,m,j,hit,fee⟩
  have bound := budget_growth fee
  rw [hit] at bound
  exact decide_eq_true ⟨nz,bound.trans (Nat.mul_le_mul_left _ ((weight_le p).trans lt))⟩

def search (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,y,_ => found n y
  | t+1,y,a => plausible n y a &&
      (found n y || search n t (2*y) a ||
        (decide (y%6=4 ∧ 0<a) && search n t (y/3) (a-1)))

theorem search_iff (n t y a : ℕ) : search n t y a=true ↔ Allowed n t y a := by
  induction t generalizing y a with
  | zero => exact VisitRay.correct n 0 y a
  | succ t ih =>
    rw [search,Bool.and_eq_true]
    simp only [Bool.or_eq_true,Bool.and_eq_true,found,decide_eq_true_eq,ih,←more]
    exact and_iff_right_of_imp stays

def probe (n d i : ℕ) :=
  let price := oddMoves n i+d
  search n (i+3*price) ((collatzStep^[i]) n) price

theorem probe_iff (n d i : ℕ) : probe n d i=true ↔ VisitRay.By n d i := by
  rw [←VisitRay.read_iff,VisitRay.read,probe,search_iff,VisitRay.correct]

end CollatzMarks.Seventh
