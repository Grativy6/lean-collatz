import CollatzMarks.Mirror.First
import CollatzMarks.ShortReturn.Intervals

/-! A late meeting with different immediate parents is fresh once
the common value exceeds every possible short-cycle bound. -/
namespace CollatzMarks.LongReturn
open Reverse

private theorem affine (x t : ℕ) :
    ∃ a b c, 2^a*(collatzStep^[t]) x=3^b*x+c ∧ a≤t ∧ c<4^t ∧
      (c=0 → b=0 ∧ a=t) := by
  induction t with
  | zero => exact ⟨0,0,0,by simp,le_rfl,by decide,by simp⟩
  | succ t ih =>
    obtain ⟨a,b,c,eq,le,lt,zero⟩ := ih
    let y := (collatzStep^[t]) x
    by_cases e : y%2=0
    · refine ⟨a+1,b,c,?_,by omega,by rw [pow_succ];omega,by intro h;obtain ⟨rfl,rfl⟩:=zero h;simp⟩
      rw [Function.iterate_succ_apply',pow_succ,Nat.mul_assoc]
      have h : 2*collatzStep y=y := by rw [collatzStep,if_pos (Nat.even_iff.mpr e)];omega
      exact (congrArg (2^a * ·) h).trans eq
    · have pos := Nat.two_pow_pos a
      have small : 2^a≤4^t :=
        (Nat.pow_le_pow_right (by decide) le).trans (Nat.pow_le_pow_left (by decide) t)
      refine ⟨a,b+1,3*c+2^a,?_,by omega,by rw [pow_succ];omega,by omega⟩
      rw [Function.iterate_succ_apply',collatzStep,if_neg (mt Nat.even_iff.mp e),
        Nat.mul_add,mul_one,Nat.mul_left_comm,eq,pow_succ]
      ring

theorem small_cycle {x t : ℕ} (pos : 0<t) (h : (collatzStep^[t]) x=x) :
    x<4^t := by
  by_cases z : x=0
  · rw [z];positivity
  obtain ⟨a,b,c,eq,_,lt,base⟩ := affine x t
  rw [h] at eq
  by_cases no : c=0
  · obtain ⟨rfl,rfl⟩ := base no
    rw [pow_zero,one_mul,no,add_zero] at eq
    have gt : 1<2^a := by
      exact (show 1<2 by decide).trans_le (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤a from pos))
    have := Nat.mul_lt_mul_of_pos_right gt (by omega : 0<x)
    omega
  have inc : 3^b+1≤2^a := by
    by_contra! bad
    have := Nat.mul_le_mul_right x (show 2^a≤3^b by omega)
    omega
  have le := Nat.mul_le_mul_right x inc
  rw [Nat.add_mul,one_mul] at le
  omega

private theorem first_visit {n y j : ℕ} (hit : (collatzStep^[j]) n=y)
    (large : 4^j≤y) (i : ℕ) (lt : i<j) : (collatzStep^[i]) n≠y := by
  intro early
  have cycle : (collatzStep^[j-i]) y=y := by
    rw [←early,←Function.iterate_add_apply,Nat.sub_add_cancel lt.le,hit,early]
  exact (not_lt_of_ge large) ((small_cycle (by omega) cycle).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le j i)))

theorem first {n p i j y B : ℕ}
    (left : (collatzStep^[i+1]) n=y) (right : (collatzStep^[j+1]) p=y)
    (different : (collatzStep^[i]) n ≠ (collatzStep^[j]) p)
    (li : i+1≤B) (lj : j+1≤B) (large : 4^B≤y) :
    Mirror.fresh n p (i+1) (j+1) := by
  have no₁ := first_visit left ((Nat.pow_le_pow_right (by decide) li).trans large)
  have no₂ := first_visit right ((Nat.pow_le_pow_right (by decide) lj).trans large)
  have only := ClockGap.corner left right
    (fun a h => no₁ a (Nat.lt_succ_of_le h))
    (fun a h => no₂ a (Nat.lt_succ_of_le h)) different
  exact ⟨left.trans right.symm,fun a ha b hb eq => ha.ne ((only a ha.le b hb).mp eq).1⟩

end CollatzMarks.LongReturn
