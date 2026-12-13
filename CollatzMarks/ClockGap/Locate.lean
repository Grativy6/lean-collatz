import CollatzMarks.ClockGap.Read

/-! Evaluate the scan once. A successful state is terminal.
The result records which halving first lines up all the data.
The null case concerns only the declared pair of affine lines. -/
namespace CollatzMarks.ClockGap
open Side
variable {r k t s a b j : ℕ}

def findTime : ℕ → ℕ → ℕ → Option ℕ
  | 0,m,z => if m=0 ∧ z=1 then some 0 else none
  | f+1,m,z =>
      if m=0 ∧ z=1 then some 0
      else if z=0 then none
      else if z%2=0 then (findTime f m (z/2)).map Nat.succ
      else if m=0 then none
      else (findTime f (m-1) ((z-3^m)/2)).map Nat.succ

theorem found (f a z j : ℕ) :
    findTime f a z=some j ↔ j≤f ∧ scan j a z=true := by
  induction f generalizing a z j with
  | zero =>
    cases j <;> simp [findTime,scan]
  | succ f ih =>
    cases j with
    | zero =>
      rw [findTime,scan]
      split_ifs <;> simp_all
    | succ j =>
      rw [findTime,scan]
      by_cases last : a=0 ∧ z=1
      · obtain ⟨rfl,rfl⟩ := last;simp
      rw [if_neg last]
      split_ifs <;> simp [ih]

def locate (r : ℕ) :=
  findTime (r+(width r-1)) (r-3) (difference r)

theorem reports (pick : selected r k t) (long : 3≤r)
    (pos : 0<s) (le : s<width r) :
    locate r=some (r+s) ↔ fresh (home t) (visitor t) (whenAt r s) := by
  rw [locate,found,←reading pick long pos le,reads,and_iff_right (by omega)]

theorem accepted (pick : selected r k t) (long : 3≤r)
    (pos : 0<s) (le : s<width r) (tag : locate r=some (r+s)) :
    By t 6 (whenAt r s) := by
  have eq := ((reports pick long pos le).mp tag).1
  exact ⟨_,(smaller t).1,(smaller t).2,_,le_rfl,_,eq.1,eq.2.le⟩

end CollatzMarks.ClockGap
