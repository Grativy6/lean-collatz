import CollatzMarks.UnitMinimum
import Mathlib.Data.Nat.Log

/-!
A direct visit from a smaller positive integer prime to three. We count
odd updates and permit every number of halvings, including leading ones.
-/
namespace CollatzMarks.TernaryPrice
open Reverse

def Direct (n R : ℕ) : Prop :=
  ∃ p<n, p%3≠0 ∧ ∃ j, (collatzStep^[j]) p=n ∧ oddMoves p j≤R

def Least (n r : ℕ) : Prop := Direct n r ∧ ∀ b<r, ¬Direct n b

theorem least_of_direct {n R : ℕ} (ok : Direct n R) : ∃ r≤R, Least n r := by
  classical
  have ex : ∃ r, Direct n r := ⟨R,ok⟩
  exact ⟨Nat.find ex,Nat.find_min' ex ok,Nat.find_spec ex,fun _ ↦ Nat.find_min ex⟩

theorem Direct.settles {n R : ℕ} (h : Direct n R) : RunPair.Settled n := by
  obtain ⟨p,less,unit,j,hit,_⟩ := h
  exact .inr ⟨p,less,unit,0,j,hit.symm⟩

/-- Drop only the initial halvings, preserving the odd price. -/
theorem normalize {n p j : ℕ} (odd : n%2=1) (unit : p%3≠0)
    (hit : (collatzStep^[j]) p=n) :
    ∃ b q w, p=2^b*q ∧ q%3≠0 ∧ History 3 q w n ∧
      w.length=oddMoves p j ∧ b+w.length+w.sum=j := by
  obtain ⟨b,q,hq,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show p≠0 by omega)
  have small : b≤j := by
    by_contra! lt
    have e : p=2^j*(2^(b-j)*q) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le lt.le,eq]
    rw [e,halve_pow] at hit
    have : 2 ∣ n := hit ▸ ((dvd_pow_self 2 (by omega : b-j≠0)).trans (dvd_mul_right _ _))
    omega
  have kept : q%3≠0 := by
    intro bad
    have := (Nat.dvd_iff_mod_eq_zero.mpr bad).trans (dvd_mul_left q (2^b))
    rw [←eq] at this
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le small
  have land : (collatzStep^[d]) q=n := by
    rw [hd,Nat.add_comm,Function.iterate_add_apply,eq,halve_pow] at hit
    exact hit
  obtain ⟨w,path,cost,time⟩ := history_of_visit (Nat.odd_iff.mp hq) odd land
  refine ⟨b,q,w,eq,kept,path,?_,by omega⟩
  rw [hd,oddMoves_add,eq,oddMoves_halves,halve_pow,Nat.zero_add,cost]

private theorem stays_unit {x y a : ℕ} (e : 3*x+1=2^a*y) : y%3≠0 := by
  intro hz
  have d := (Nat.dvd_iff_mod_eq_zero.mpr hz).trans (dvd_mul_left y (2^a))
  rw [←e] at d
  omega

theorem unit_end {x y : ℕ} {w : List ℕ} (h : History 3 x w y)
    (unit : x%3≠0) : y%3≠0 := by
  induction h with
  | nil => exact unit
  | cons _ _ e _ ih => exact ih (stays_unit e)

theorem word_direct {x n R : ℕ} {w : List ℕ} (h : History 3 x w n)
    (small : x<n) (unit : x%3≠0) (price : w.length≤R) : Direct n R :=
  ⟨x,small,unit,_,h.ordinary,(history_cost h).trans_le price⟩

theorem Least.lower {n r x : ℕ} {w : List ℕ} (least : Least n r)
    (h : History 3 x w n) (unit : x%3≠0) (cheap : w.length<r) : n≤x :=
  le_of_not_gt fun lt ↦ least.2 _ cheap (word_direct h lt unit le_rfl)

theorem Least.path {n r : ℕ} (odd : n%2=1) (least : Least n r) :
    ∃ x<n, x%3≠0 ∧ ∃ w, History 3 x w n ∧ w.length=r := by
  obtain ⟨p,hp,unit,j,hit,cap⟩ := least.1
  obtain ⟨b,x,w,eq,good,h,cost,_⟩ := normalize odd unit hit
  have small := (Nat.le_mul_of_pos_left x (Nat.two_pow_pos b)).trans_lt (eq.symm.trans_lt hp)
  have high : r≤w.length := le_of_not_gt fun lt ↦ small.not_ge (least.lower h good lt)
  exact ⟨x,small,good,w,h,by omega⟩

theorem Least.positive {n r : ℕ} (odd : n%2=1) (least : Least n r) : 0<r := by
  obtain ⟨x,hx,_,w,path,len⟩ := least.path odd
  cases w with
  | nil => cases path;omega
  | cons a w => simp at len;omega

/-- All later odd inputs are at least n, since a cheaper remaining path
from any one of them would defeat minimality. The first input can be lower. -/
private theorem cost_growth {F n r x : ℕ} {w : List ℕ}
    (bound : F≤n) (least : Least n r) (h : History 3 x w n) (cap : w.length≤r) :
    2^w.sum*F^w.length*n ≤ (3*F+1)^w.length*max n x := by
  induction h with
  | nil => simp
  | @cons x y z k w _ _ e path ih =>
    rw [List.length_cons] at cap
    have big := least.lower path (stays_unit e) (by omega)
    have next := ih bound least (by omega)
    rw [max_eq_right big] at next
    have one : 2^k*F*y≤(3*F+1)*max z x := by
      calc
        _ = F*(3*x+1) := by rw [e];ring
        _ = 3*F*x+F := by ring
        _ ≤ 3*F*max z x+max z x :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_right _ _)) (bound.trans (le_max_left _ _))
        _ = _ := by ring
    rw [List.sum_cons,List.length_cons]
    calc
      _ = 2^k*F*(2^w.sum*F^w.length*z) := by rw [pow_add,pow_succ];ring
      _ ≤ 2^k*F*((3*F+1)^w.length*y) := Nat.mul_le_mul_left _ next
      _ = (3*F+1)^w.length*(2^k*F*y) := by ring
      _ ≤ (3*F+1)^w.length*((3*F+1)*max z x) := Nat.mul_le_mul_left _ one
      _ = _ := by rw [pow_succ];ring

/-- A denominator barrier for powers. F is a lower bound on the target
number itself. It makes no assertion about convergence up to F. -/
def Gap (F R : ℕ) : Prop := ∀ s r : ℕ, 0<r → r≤R →
  2^s*F^r ≤ (3*F+1)^r → 2^s < 3^r

theorem gap_of_neighbors {F R a b c d : ℕ} (pos : 0<F) (cap : R<b+d)
    (det : b*c=a*d+1) (left : PowerCheck.test 3 1 b a true=true)
    (right : PowerCheck.test (3*F+1) F d c false=true) : Gap F R := by
  intro s r price ok high
  by_contra! le
  have lo : 2^a < 3^b := by simpa using PowerCheck.lower (by decide : 0<1) left
  have strict : 2^(a*r) < 2^(b*s) := calc
    _ = (2^a)^r := pow_mul _ _ _
    _ < (3^b)^r := Nat.pow_lt_pow_left lo price.ne'
    _ = (3^r)^b := by rw [←pow_mul,Nat.mul_comm b r,pow_mul]
    _ ≤ (2^s)^b := Nat.pow_le_pow_left le _
    _ = _ := by rw [←pow_mul,Nat.mul_comm s b]
  have lower := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp strict
  have upper := CollatzMarks.Cycle.ratio_upper pos price high right
  exact cap.not_ge ((CollatzMarks.Cycle.between det lower upper).2.trans ok)

theorem gap_small : Gap 4478976 7620 :=
  gap_of_neighbors (a:=1054) (b:=665) (c:=11025) (d:=6956)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem gap_large : Gap (2^71) 72057431990 :=
  gap_of_neighbors (a:=103768467013) (b:=65470613321) (c:=10439860591) (d:=6586818670)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- At the cheapest odd price, every witnessing word has upward slope. -/
theorem Least.growth {n F R r x : ℕ} {w : List ℕ} (odd : n%2=1)
    (least : Least n r) (floor : F≤n) (gap : Gap F R) (price : r≤R)
    (h : History 3 x w n) (small : x<n) (len : w.length=r) : 2^w.sum<3^r := by
  have bound := cost_growth floor least h len.le
  rw [max_eq_left small.le,len] at bound
  exact gap _ _ (least.positive odd) price (Nat.le_of_mul_le_mul_right bound (by omega))

end CollatzMarks.TernaryPrice
