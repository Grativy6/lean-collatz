import CollatzMarks.VisitRay.Period

/-! A finite inverse reader. The visitor has its own clock. The
upper bound used here follows from the old weighted clock comparison. -/
namespace CollatzMarks.VisitRay
open Reverse
variable {n d i t y a p j : ℕ}

def found (n y : ℕ) : Bool := decide (y<n ∧ y%12=5)

def check (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,y,_ => found n y
  | t+1,y,a => found n y || check n t (2*y) a ||
    (decide (y%6=4 ∧ 0<a) && check n t (y/3) (a-1))

def Allowed (n t y a : ℕ) :=
  ∃ p<n, p%12=5 ∧ ∃ j≤t, (collatzStep^[j]) p=y ∧ oddMoves p j≤a

theorem more (n t y a : ℕ) :
    Allowed n (t+1) y a ↔ ((y<n ∧ y%12=5) ∨ Allowed n t (2*y) a) ∨
      ((y%6=4 ∧ 0<a) ∧ Allowed n t (y/3) (a-1)) := by
  constructor
  · rintro ⟨p,low,mark,j,le,hit,cost⟩
    cases j with
    | zero => rw [Function.iterate_zero_apply] at hit; exact .inl (.inl (hit ▸ And.intro low mark))
    | succ j =>
      by_cases ev : (collatzStep^[j]) p%2=0
      · obtain ⟨x,z,_⟩ := halve ev
        exact .inl (.inr ⟨p,low,mark,j,by omega,by omega,by omega⟩)
      obtain ⟨x,z,_⟩ := triple ev
      exact .inr ⟨⟨by omega,by omega⟩,p,low,mark,j,by omega,by omega,by omega⟩
  rintro ((⟨low,mark⟩|⟨p,low,mark,j,le,hit,cost⟩)|⟨⟨m,positive⟩,p,low,mark,j,le,hit,cost⟩)
  · exact ⟨_,low,mark,0,by omega,rfl,Nat.zero_le _⟩
  · obtain ⟨x,z,_⟩ := halve (by omega : (collatzStep^[j]) p%2=0)
    exact ⟨_,low,mark,j+1,by omega,by omega,by omega⟩
  obtain ⟨x,z,_⟩ := triple (by omega : (collatzStep^[j]) p%2≠0)
  exact ⟨_,low,mark,j+1,by omega,by omega,by omega⟩

theorem correct (n t y a : ℕ) : check n t y a=true ↔ Allowed n t y a := by
  induction t generalizing y a with
  | zero => simp [Allowed,check,found,oddMoves]
  | succ t ih =>
    rw [more]
    simp only [check, Bool.or_eq_true, Bool.and_eq_true,found,decide_eq_true_eq,ih]

def read (n d i : ℕ) :=
  let price := oddMoves n i+d
  check n (i+3*price) ((collatzStep^[i]) n) price

theorem read_iff (n d i : ℕ) : read n d i=true ↔ By n d i := by
  rw [read,correct,at_base]
  constructor
  · rintro ⟨p,low,mark,j,_,hit,fee⟩
    exact ⟨_,low,j,mark,hit,fee⟩
  rintro ⟨p,low,j,mark,hit,fee⟩
  have := clock_lt low hit.symm
  exact ⟨_,low,mark,j,by omega,hit,fee⟩

end CollatzMarks.VisitRay
