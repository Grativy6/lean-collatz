import CollatzMarks.Fifth.Offset

/-! Keep the original size test and the remaining odd price
separate when stepping backward from a meeting. -/
namespace CollatzMarks.Fifth
open MovingCut Across Reverse Entrance
variable {n x y z d h i : ℕ}

def Comes (n h x : ℕ) := ∃ p<n, p%12=5 ∧ AtCost p x h

theorem at_end (n i : ℕ) :
    By n i ↔ Comes n (oddMoves n i + 12) ((collatzStep^[i]) n) := by
  simp only [By,Comes,at_last]

theorem unit (yes : Comes n h x) : x%3≠0 := by
  obtain ⟨p,_,mark,j,rfl,_⟩ := yes
  clear * - mark j
  induction j with
  | zero => rw [Function.iterate_zero_apply];omega
  | succ j ih =>
    rw [Function.iterate_succ_apply',collatzStep]
    simp only [Nat.even_iff]
    split <;> omega

theorem cut (high : n≤y) : Comes n (d+1) y ↔
    ∃ b x, x%2=1 ∧ 3*x+1=2^b*y ∧ Comes n d x := by
  constructor
  · rintro ⟨p,low,tag,h⟩
    obtain ⟨b,x,odd,eq,prior⟩ := (Fourth.peel high low).mp h
    exact ⟨b,x,odd,eq,_,low,tag,prior⟩
  rintro ⟨b,x,odd,eq,p,low,tag,h⟩
  exact ⟨p,low,tag,(Fourth.peel high low).mpr ⟨b,x,odd,eq,h⟩⟩

/-- At an odd target with z = 2 modulo 3, zero trailing halves
is the old answer. One or two trailing halves cannot be fresh. -/
theorem odd_fork (high : n≤3*z+1) (odd : z%2=1) (m : z%3=2) (w : 8*(3*z+1)=y) :
    Comes n (d+1) (3*z+1) ↔ Comes n d z ∨
      ∃ r x, x%2=1 ∧ 3*x+1=2^r*y ∧ Comes n d x := by
  rw [cut high]
  constructor
  · rintro ⟨b,x,h,eq,yes⟩
    have nz := unit yes
    rcases b with _|(_|(_|r))
    · rw [pow_zero,one_mul] at eq
      exact .inl (by rwa [show z=x by omega])
    · rw [pow_one] at eq;omega
    · norm_num at eq;omega
    exact .inr ⟨r,x,h,by rw [←w,←Nat.mul_assoc,show 8=2^3 by decide,←pow_add];exact eq,yes⟩
  rintro (old|⟨r,x,h,eq,yes⟩)
  · exact ⟨0,z,odd,by simp,old⟩
  exact ⟨r+3,x,h,by rw [pow_add,Nat.mul_assoc,show 2^3=8 by decide,w,eq],yes⟩

/-- A halving cannot add a visit if the new value is not itself
a checkpoint and any potential odd predecessor is impossible. -/
theorem quiet (half : (collatzStep^[i]) n=2*y)
    (no : y%12≠5 ∨ n≤y) (block : y%3≠1 ∨ y%9=1) :
    By n (i+1) ↔ By n i := by
  refine ⟨?_,monotone (Nat.le_succ _)⟩
  obtain ⟨step,cost,_⟩ := VisitRay.halve (by omega : (collatzStep^[i]) n%2=0)
  rw [at_end,at_end,step,cost,half,show 2*y/2=y by omega]
  rintro ⟨p,low,tag,j,hit,fee⟩
  cases j with
  | zero => rw [Function.iterate_zero_apply] at hit;omega
  | succ j =>
    rw [Function.iterate_succ_apply',collatzStep] at hit
    rw [oddMoves] at fee
    have nz := unit (n:=n) (h:=oddMoves p j) (x:=(collatzStep^[j]) p)
      ⟨p,low,tag,j,rfl,le_rfl⟩
    simp only [Nat.even_iff] at hit
    split at hit
    · exact ⟨_,low,tag,j,by omega,by omega⟩
    omega

end CollatzMarks.Fifth
