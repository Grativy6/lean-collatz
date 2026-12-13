import CollatzMarks.VisitRay.Floor

/-! A comparison start gets its own deadline. Above the checked
floor it is enough to cover all lifts at zero extra price, allowing
the deadline to depend on the base. -/
namespace CollatzMarks.VisitRay
open Reverse
variable {p n i j d : ℕ}

/-- The actual index of the visitor can vary with the lift.
Once a base route has a sufficient slope we need no new search. -/
theorem lift_all (low : p<n) (link : Ready n d i p j)
    (slope : velocity n d i p j ≤ stride n d i) (k : ℕ) :
    By (target n d i k) d i :=
  (at_base ..).mpr ⟨_,Nat.add_lt_add_of_lt_of_le low (Nat.mul_le_mul_right k slope),j,link.up k⟩

theorem to_one (mark : n%12=5) (large : 5<n) (hit : (collatzStep^[i]) n=1) :
    Ready n 0 i 5 5 ∧ velocity n 0 i 5 5 ≤ stride n 0 i := by
  have paid : 1 ≤ oddMoves n i := by
    cases i with
    | zero => rw [Function.iterate_zero_apply] at hit;omega
    | succ i =>
      clear hit
      induction i with
      | zero => simp [oddMoves,oddUpdate,show n%2≠0 by omega]
      | succ i ih => rw [oddMoves];omega
  have ok : Ready n 0 i 5 5 := ⟨by decide, by rw [hit];decide,
    by rw [show oddMoves 5 5=1 by decide];omega⟩
  refine ⟨ok,(stride_iff ok).mpr ?_⟩
  have bound := (envelope n i).1
  rw [hit,mul_one] at bound
  rw [show halves 5 5=4 by decide,show oddMoves 5 5=1 by decide]
  have := (Nat.mul_le_mul_left (3^oddMoves n i) (show 6 ≤ n by omega)).trans bound
  norm_num
  omega

/-- Unrestricted ordinary Collatz is equivalent to this cover.
There is no uniform bound on the deadline in this statement. -/
theorem cover : CollatzTarget ↔
    ∀ n > 4478976, n%12=5 → ∃ i, ∀ k, By (target n 0 i k) 0 i := by
  constructor
  · intro all n high mark
    obtain ⟨i,hit⟩ := all n (by omega)
    have large : 5<n := by omega
    obtain ⟨link,slope⟩ := to_one mark large hit
    exact ⟨i,lift_all large link slope⟩
  intro every
  apply collatz_of_no_least_failing_return
  intro n bad
  have mark := bad.at_five
  by_cases low : n ≤ 4478976
  · obtain ⟨j,done⟩ := reaches_one_through_period n (by omega) low
    exact bad.avoids_one j done
  obtain ⟨i,all⟩ := every n (by omega) mark
  have yes : By n 0 i := by simpa [target] using all 0
  obtain ⟨p,lt,j,h,meet,_⟩ := (at_base ..).mp yes
  exact bad.no_smaller_meeting lt h ⟨i,j,meet.symm⟩

end CollatzMarks.VisitRay
