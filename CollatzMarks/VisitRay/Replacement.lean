import CollatzMarks.VisitRay.Ordinary

/-! An arbitrary checkpoint path can be replaced whenever it dips
below one forty-third of the comparison start. One odd update buys a
fresh entrance. This keeps the accumulated affine error linear in price. -/
namespace CollatzMarks.VisitRay
open Reverse
variable {x y n p j b t q h : ℕ}

private theorem one_odd (mark : p%12=5) (scale : 3*p+1=2^b*y) :
    (collatzStep^[1+b]) p=y ∧ oddMoves p (1+b)=1 ∧ halves p (1+b)=b := by
  induction b generalizing y with
  | zero =>
    simp only [pow_zero,one_mul] at scale
    have e : (collatzStep^[0]) p%2≠0 := by simp;omega
    simpa [oddMoves,halves,scale] using triple e
  | succ b ih =>
    rw [pow_succ,Nat.mul_assoc] at scale
    obtain ⟨hit,h,e⟩ := ih scale
    obtain ⟨step,l,r⟩ := halve (by omega : (collatzStep^[1+b]) p%2=0)
    exact ⟨by rw [←Nat.add_assoc,step,hit];omega,
      by rw [←Nat.add_assoc,l,h],by rw [←Nat.add_assoc,r,e]⟩

theorem portal (unit : y%3 ≠ 0) :
    ∃ p j, p%12=5 ∧ (collatzStep^[j]) p=y ∧ oddMoves p j=1 ∧
      2^halves p j ≤ 128 ∧ 2^halves p j*y=3*p+1 := by
  have table : ∀ u ∈ List.range 36, u%3≠0 →
      ∃ a ∈ List.range 8, (2^a*u)%36=16 := by decide +kernel
  obtain ⟨a,small,get⟩ := table (y%36) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) (by omega)
  rw [Nat.mul_mod_mod] at get
  let v := 2^a*y/3
  have scale : 3*v+1=2^a*y := by unfold v;omega
  have mark : v%12=5 := by omega
  obtain ⟨hit,cost,even⟩ := one_odd mark scale
  refine ⟨v,_,mark,hit,cost,?_,by rw [even,scale]⟩
  rw [even]
  exact Nat.pow_le_pow_right (by decide : 0<2) (show a≤7 from Nat.le_of_lt_succ (List.mem_range.mp small))

private theorem along (mark : p%12=5) (j : ℕ) :
    (collatzStep^[j]) p%3≠0 ∧ (j=0 ∨ 1≤oddMoves p j) := by
  induction j with
  | zero => simp;omega
  | succ j ih =>
    by_cases e : (collatzStep^[j]) p%2=0
    · obtain ⟨hit,h,_⟩ := halve e
      have nz : j≠0 := by intro z;subst j;simp at e;omega
      omega
    obtain ⟨hit,h,_⟩ := triple e
    omega

/-- Capture the inverse multiplier and its endpoint product. -/
def Tight (n h p j : ℕ) :=
  2^halves p j ≤ 45*3^oddMoves p j ∧
  2^halves p j*((collatzStep^[j]) p) ≤ (n+15*h)*3^oddMoves p j

private theorem next_weight (old : Tight n h p j)
    (fee : h + oddUpdate ((collatzStep^[j]) p) = t) :
    2^halves p (j+1)*((collatzStep^[j+1]) p) ≤ (n+15*t)*3^oddMoves p (j+1) := by
  obtain ⟨slope,weight⟩ := old
  by_cases e : (collatzStep^[j]) p%2=0
  · rw [oddUpdate,if_pos e] at fee
    obtain ⟨step,cost,hs⟩ := halve e
    rw [step,cost,hs,pow_succ,Nat.mul_assoc,show 2*((collatzStep^[j]) p/2)=(collatzStep^[j]) p by omega,
        ←fee,add_zero]
    exact weight
  rw [oddUpdate,if_neg e] at fee
  obtain ⟨step,cost,hs⟩ := triple e
  rw [←fee,step,cost,hs,pow_succ]
  calc
    _ = 3*(2^halves p j*((collatzStep^[j]) p))+2^halves p j := by ring
    _ ≤ 3*((n+15*h)*3^oddMoves p j)+45*3^oddMoves p j := by omega
    _ = _ := by ring

/-- For any marked path from p ≤ n, we can find a path to the same
place with no higher odd cost and a controlled multiplier. Either it
starts below n, or it is exactly the original path. -/
theorem replace_path (mark : p%12=5) (size : p≤n) (room : 323*oddMoves p j ≤ n) :
    ∃ q t, q%12=5 ∧ (q<n ∨ (q=p ∧ t=j)) ∧
      (collatzStep^[t]) q = (collatzStep^[j]) p ∧ oddMoves q t ≤ oddMoves p j ∧
      Tight n (oddMoves p j) q t := by
  induction j with
  | zero =>
    exact ⟨p,0,mark,.inr ⟨rfl,rfl⟩,rfl,le_rfl,by simpa [Tight,halves,oddMoves]⟩
  | succ j ih =>
    let y := (collatzStep^[j+1]) p
    by_cases low : 43*y<n
    · obtain ⟨unit,early⟩ := along mark (j+1)
      obtain ⟨q,t,m,hit,cost,b,eq⟩ := portal unit
      have small : q<n := by
        have hi := Nat.mul_le_mul_right y b
        change 2^halves q t*y=3*q+1 at eq
        omega
      refine ⟨q,t,m,.inl small,hit,by omega,?_⟩
      simp only [Tight,hit,cost,pow_one,eq]
      omega
    have inc : oddMoves p j ≤ oddMoves p (j+1) := by rw [oddMoves];omega
    obtain ⟨q,t,m,lt,hit,cost,old⟩ := ih (by omega)
    have endpt : (collatzStep^[t+1]) q = y := by
      unfold y;rw [Function.iterate_succ_apply',hit,Function.iterate_succ_apply']
    have fee : oddMoves p j + oddUpdate ((collatzStep^[t]) q) = oddMoves p (j+1) := by
      rw [hit,oddMoves]
    have weight := next_weight old fee
    refine ⟨q,t+1,m,Or.imp_right (fun e => ⟨e.1,congrArg Nat.succ e.2⟩) lt,
      endpt,by rw [oddMoves];omega,?_,weight⟩
    rw [endpt] at weight
    have pos : 0<n := by omega
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ ≤ 2^halves q (t+1)*(43*y) := Nat.mul_le_mul_left _ (by omega)
      _ = 43*(2^halves q (t+1)*y) := by ring
      _ ≤ 43*((n+15*oddMoves p (j+1))*3^oddMoves q (t+1)) :=
        Nat.mul_le_mul_left _ weight
      _ = (43*(n+15*oddMoves p (j+1)))*3^oddMoves q (t+1) := by ring
      _ ≤ (45*n)*3^oddMoves q (t+1) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

end CollatzMarks.VisitRay
