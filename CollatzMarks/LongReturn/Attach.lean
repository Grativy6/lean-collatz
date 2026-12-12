import CollatzMarks.LongReturn.Route
import CollatzMarks.DeepAncestors
import Mathlib.Tactic.Positivity

/-! Use the free ternary digits left by the inverse path to attach
a run of one-cuts and a single initial two-cut. -/
namespace CollatzMarks.LongReturn
open Reverse
open private shift_multiple from CollatzMarks.DeepAncestors

theorem prescribe (z h s : ℕ) :
    ∃ t, ∀ j, ∃ d, z+2^s*(t+3^(h+2)*j)+1=3^h*d ∧ (2^h*d)%9=5 := by
  let k := 3^(h+2)
  have cp : Nat.Coprime (2^(h+s)) k :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨t,hit⟩ := shift_multiple cp (by unfold k;positivity) (2^h*(z+1)+4*3^h)
  refine ⟨t,fun j => ?_⟩
  let u := z+2^s*(t+3^(h+2)*j)+1
  have all : k∣2^h*u+4*3^h := by
    have eq : 2^h*u+4*3^h=(2^h*(z+1)+4*3^h+2^(h+s)*t)+k*(2^(h+s)*j) := by
      unfold u k;rw [pow_add 2];ring
    rw [eq];exact dvd_add hit (dvd_mul_right _ _)
  have sub : 3^h∣2^h*u :=
    (Nat.dvd_add_iff_left (dvd_mul_left (3^h) 4)).mpr
      ((pow_dvd_pow 3 (show h≤h+2 by omega)).trans all)
  obtain ⟨d,eq⟩ := (((by decide : Nat.Coprime 3 2).pow_left h).pow_right h).dvd_of_dvd_mul_left sub
  refine ⟨d,eq,?_⟩
  rw [eq,Nat.mul_left_comm, Nat.mul_comm 4,←Nat.mul_add] at all
  unfold k at all
  rw [pow_add] at all
  have := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<3^h) all
  norm_num at this
  omega

theorem ones {x z d h : ℕ} (initial : x+1=2^h*d) (last : z+1=3^h*d) :
    (collatzStep^[2*h]) x=z ∧ oddMoves x (2*h)=h := by
  induction h generalizing x d with
  | zero =>
    norm_num at initial last
    exact ⟨by simp;omega,rfl⟩
  | succ h ih =>
    rw [pow_succ',Nat.mul_assoc] at initial
    have a : collatzStep x=3*x+1 := by
      rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
    have b : (collatzStep^[2]) x=(3*x+1)/2 := by
      change collatzStep (collatzStep x)=_
      rw [a,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
    have next : (collatzStep^[2]) x+1=2^h*(3*d) := by rw [b,Nat.mul_left_comm];omega
    rw [pow_succ,Nat.mul_assoc] at last
    obtain ⟨hit,ct⟩ := ih next last
    have price : oddMoves x 2=1 := by
      have one : oddUpdate x=1 := if_neg (by omega : x%2≠0)
      have none : oddUpdate (3*x+1)=0 := if_pos (by omega : (3*x+1)%2=0)
      simp [oddMoves,a,one,none]
    rw [Nat.mul_succ,Function.iterate_add_apply,hit,Nat.add_comm (2*h),oddMoves_add,price,ct,
      Nat.add_comm 1]
    exact ⟨rfl,rfl⟩

theorem attach {h z d : ℕ} (last : z+1=3^h*d) (phase : (2^h*d)%9=5) :
    ∃ p, p%12=5 ∧ (collatzStep^[3+2*h]) p=z ∧ oddMoves p (3+2*h)=1+h ∧
      3^(h+1)*(p+1) < 4*2^h*(z+1) ∧ 3^h*(3*p+5)=4*2^h*(z+1) := by
  let x := 2^h*d-1
  have init : x+1=2^h*d := by unfold x;omega
  let p := (4*x-1)/3
  have val : 3*p+1=4*x := by unfold p;omega
  obtain ⟨a,b⟩ := cut (x:=x) (a:=2) (by decide) val
  obtain ⟨c,e⟩ := ones init last
  refine ⟨p,by unfold p;omega,?_,?_,?_,?_⟩
  · rw [Nat.add_comm,Function.iterate_add_apply];exact (congrArg (collatzStep^[2*h]) a).trans c
  · rw [oddMoves_add,show oddMoves p 3=1 from b,show (collatzStep^[3]) p=x from a,e]
  · calc
      _ = 3^h*(3*(p+1)) := by rw [pow_succ,Nat.mul_assoc]
      _ < 3^h*(4*(x+1)) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = _ := by rw [init,last];ring
  rw [show 3*p+5=4*(x+1) by omega,init,last]
  ring

end CollatzMarks.LongReturn
