import CollatzMarks.VisitRay.Ordinary

/-! The two possible entrances to the fourth ordinary target tick.
If the target halves, the only fresh entry starts at the meeting itself.
If it triples, undo up to two odd updates on the visitor side. -/
namespace CollatzMarks.Fourth
open MovingCut Across Reverse Entrance Thin
variable {n p d y x u r s : ℕ}

theorem first_three (mark : n%12=5) :
    4*((collatzStep^[3]) n)=3*n+1 ∧ oddMoves n 3=1 := by
  have r : n=4*(n/4)+1 := by omega
  constructor
  · have h : (collatzStep^[3]) n=3*(n/4)+1 := by
      conv_lhs => rw [r]
      exact three_steps_four_one _
    omega
  obtain ⟨s₁,o₁,_⟩ := VisitRay.triple (by simpa using (show n%2≠0 by omega) :
    (collatzStep^[0]) n%2≠0)
  rw [Function.iterate_zero_apply] at s₁
  obtain ⟨s₂,o₂,_⟩ := VisitRay.halve (by rw [s₁];omega : (collatzStep^[1]) n%2=0)
  have o₃ := (VisitRay.halve (by rw [s₂,s₁];omega : (collatzStep^[2]) n%2=0)).2.1
  rw [show 3=2+1 by rfl,o₃,o₂,o₁,oddMoves]

theorem even_cut (mark : n%12=5) (arm : n%8=5) :
    By n 4 ↔ By n 3 ∨ n%96=77 := by
  obtain ⟨base,fee⟩ := first_three mark
  obtain ⟨step,price,_⟩ := VisitRay.halve (by omega : (collatzStep^[3]) n%2=0)
  change (collatzStep^[4]) n=_ at step
  change oddMoves n 4=_ at price
  constructor
  · rintro ⟨p,lt,m,yes⟩
    obtain ⟨j,meet,cost⟩ := at_last.mp yes
    cases j with
    | zero => rw [Function.iterate_zero_apply] at meet; right;omega
    | succ j =>
      rw [Function.iterate_succ_apply',collatzStep] at meet
      rw [oddMoves] at cost
      split at meet
      · next h =>
        rw [Nat.even_iff] at h
        exact .inl ⟨p,lt,m,at_last.mpr ⟨j,by omega,by omega⟩⟩
      omega
  rintro (yes|rem)
  · exact monotone (by decide) yes
  exact ⟨(collatzStep^[4]) n,by omega,by omega,at_last.mpr ⟨0,rfl,Nat.zero_le _⟩⟩

theorem peel (high : n≤y) (lt : p<n) :
    AtCost p y (d+1) ↔ ∃ b x, x%2=1 ∧ 3*x+1=2^b*y ∧ AtCost p x d := by
  constructor
  · rintro ⟨j,hit,paid⟩
    exact Beyond.last_odd high lt hit paid
  rintro ⟨b,x,odd,eq,j,hit,paid⟩
  have step : (collatzStep^[j+1]) p=2^b*y := by
    rw [Function.iterate_succ_apply',hit,collatzStep,if_neg (by rw [Nat.even_iff];omega),eq]
  refine ⟨j+1+b,?_,?_⟩
  · rw [Nat.add_comm,Function.iterate_add_apply,step,halve_pow]
  rw [oddMoves_add,step,oddMoves_halves,oddMoves]
  simp [hit,oddUpdate,odd,paid]

/-- r is the number of trailing halves beyond two.
The first two halves cancel the denominator of the target. -/
def Door (n r s u : ℕ) :=
  u%2=1 ∧ ∃ x, x%2=1 ∧ 3*x+1=2^r*(9*n+7) ∧ 3*u+1=2^s*x

theorem window (door : Door n r s u) : Band n (r+s) 0 u := by
  obtain ⟨uodd,x,xodd,prior,last⟩ := door
  have spos : 0<s := by by_contra! h;rw [show s=0 by omega,pow_zero,one_mul] at last;omega
  have : 2 ≤ 2^s := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤s from spos)
  have eq := congrArg (fun z => 2^s*z) prior
  change 2^s*(3*x+1)=2^s*(2^r*(9*n+7)) at eq
  rw [Nat.mul_add,Nat.mul_left_comm,←last,Nat.mul_one,←Nat.mul_assoc (2^s),
    ←pow_add,Nat.add_comm s r,Nat.mul_add (2^_),Nat.mul_left_comm (2^_) 9] at eq
  have ge := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_left s r)
  have pos := Nat.two_pow_pos (r+s)
  unfold Band;rw [pow_zero,one_mul,Nat.mul_succ]
  rw [Nat.mul_comm (2^_) 7] at eq
  omega

theorem allow (mark : n%12=5) (door : Door n r s u) :
    (∃ p<n, p%12=5 ∧ AtCost p u 12) ↔ Reach (r+s) 0 u := by
  rw [←entry_iff mark (window door) (by decide)]
  constructor
  · rintro ⟨p,lt,m,j,hit,paid⟩
    obtain ⟨w,there,duration⟩ := Cycle.ordinary_to_short door.1 hit
    have fee := (Incoming.profile_bill w p).1
    rw [duration] at fee
    exact ⟨p,lt,m,w,there,by omega⟩
  rintro ⟨p,lt,m,w,there,paid⟩
  obtain ⟨fee,hit⟩ := Incoming.profile_bill w p
  exact ⟨p,lt,m,_,hit.trans there,by omega⟩

end CollatzMarks.Fourth
