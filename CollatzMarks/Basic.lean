import Mathlib.Algebra.Ring.Parity
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-! The ordinary Collatz step, its descent reduction, and the arithmetic of recorded cuts. -/
namespace CollatzMarks

/-- Same step as the pinned Formal Conjectures target. -/
def collatzStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

/-- This is the open universal target, not a theorem or a premise. -/
def CollatzTarget : Prop :=
  ∀ n : ℕ, 0 < n → ∃ m : ℕ, (collatzStep^[m]) n = 1

/-- A sufficient eventual-descent proposition. -/
def DescentTarget : Prop :=
  ∀ n : ℕ, 1 < n → ∃ j : ℕ, 0 < (collatzStep^[j]) n ∧ (collatzStep^[j]) n < n

/-- The known loop, with the ordinary (not shortcut) step. -/
theorem one_cycle : collatzStep 1 = 4 ∧ collatzStep 4 = 2 ∧ collatzStep 2 = 1 := by
  decide

/-- Reaching a smaller positive iterate from every start above one implies full convergence. -/
theorem collatz_of_descent (h : DescentTarget) : CollatzTarget := by
  intro n
  refine Nat.strongRecOn n ?_
  intro x ih hx
  by_cases h1 : x = 1
  · subst x
    exact ⟨0, rfl⟩
  · have hx1 : 1 < x := by omega
    obtain ⟨j, hjpos, hjlt⟩ := h x hx1
    obtain ⟨k, hk⟩ := ih _ hjlt hjpos
    refine ⟨k + j, ?_⟩
    rw [Function.iterate_add_apply, hk]

/-- The one-step lifted mark recurrence. Here q is the earned cut factor 2^k
    and s is the previous accumulated factor 2^K. Exactness is a premise. -/
theorem lift_cut (a n m q s : ℕ) (h : a * n + 1 = q * m) :
    (s * q) * m = a * (s * n) + s := by
  calc
    (s * q) * m = s * (q * m) := by ring
    _ = s * (a * n + 1) := by rw [← h]
    _ = a * (s * n) + s := by ring

/-- One block F(n)=(A*n+S)/Q. Transport its signed defect without division.
    The eventual repetition bound needs an additional divisibility argument. -/
theorem defect_transport (A Q S n m : ℤ) (h : Q * m = A * n + S) :
    Q * ((Q - A) * m - S) = A * ((Q - A) * n - S) := by
  calc
    Q * ((Q - A) * m - S) = (Q - A) * (Q * m) - Q * S := by ring
    _ = (Q - A) * (A * n + S) - Q * S := by rw [h]
    _ = A * ((Q - A) * n - S) := by ring

end CollatzMarks
