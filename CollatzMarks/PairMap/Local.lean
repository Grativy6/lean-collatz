import CollatzMarks.PairMap.Powers
import CollatzMarks.Mirror.At53.Entries

/-! A certificate at one parameter must survive a common perturbation
to certify its neighbours. Both clocks can be chosen independently. -/
namespace CollatzMarks.PairMap
open Reverse
open private shift from CollatzMarks.Mirror.At53.Entries

/-- How far a change of 2^(h+1) in the parameter moves this endpoint. -/
def rate (A x i h : ℕ) := 2^(h+1-i)*6^(oddMoves x i)*A

/-- One meeting with matching rates. The intercepts x,y are the
actual inputs at the chosen parameter, before the perturbation. -/
def Balanced (A B x y : ℕ) : Prop :=
  ∃ i j h, i≤h ∧ j≤h ∧ (collatzStep^[i]) x=(collatzStep^[j]) y ∧
    rate A x i h=rate B y j h

def Fixed (A B x y : ℕ) : Prop :=
  ∃ d i j : ℕ, ∀ t, (collatzStep^[i]) (x+A*(2^d*t))=(collatzStep^[j]) (y+B*(2^d*t))

/-- A finite budget in a binary neighbourhood. The clocks themselves
are allowed to depend on the unseen digits. -/
def Bounded (A B x y : ℕ) : Prop :=
  ∃ d H : ℕ, ∀ t, ∃ i≤H, ∃ j≤H,
    (collatzStep^[i]) (x+A*(2^d*t))=(collatzStep^[j]) (y+B*(2^d*t))

variable {A B x y i j h t : ℕ}

theorem translate (le : i≤h) (A x t : ℕ) :
    (collatzStep^[i]) (x+A*(2^(h+1)*t))=(collatzStep^[i]) x+rate A x i h*t := by
  let a := oddMoves x i
  let v := 2^(h-i+a)*A*t
  have small : a ≤ i := Mirror.moves_le x i
  have orig : 2^(i-a)*(2*v)=A*(2^(h+1)*t) := by
    unfold v
    rw [show 2^(h+1)=2^(i-a)*2^(h-i+a)*2 by rw [←pow_add,←pow_succ];congr 1;omega]
    ring
  have step : 3^a*(2*v)=rate A x i h*t := by
    change _ = 2^(h+1-i)*6^a*A*t
    unfold v
    rw [show 6=(2:ℕ)*3 by decide,mul_pow,pow_add,
      show h+1-i=h-i+1 by omega,pow_succ 2 (h-i)]
    ring
  rw [←orig,←step]
  exact (shift (x:=x) (t:=i) (k:=a) rfl rfl v).1

theorem Balanced.fixed (ok : Balanced A B x y) : Fixed A B x y := by
  obtain ⟨i,j,h,a,b,meet,eq⟩ := ok
  exact ⟨h+1,i,j,fun t => by rw [translate a,translate b,meet,eq]⟩

theorem Fixed.bounded (ok : Fixed A B x y) : Bounded A B x y := by
  obtain ⟨d,i,j,all⟩ := ok
  exact ⟨d,max i j,fun t => ⟨i,le_max_left ..,j,le_max_right ..,all t⟩⟩

private theorem height (i x : ℕ) : (collatzStep^[i]) x ≤ 4^i*x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ',Nat.mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left _ ih)
    simp only [collatzStep,Nat.even_iff]
    split <;> omega

/-- A single sufficiently large perturbation is conclusive about all
clocks in the box. Take the equality modulo t to recover the old values. -/
theorem recover (li : i≤h) (lj : j≤h) (big : 4^h*(x+y)<t)
    (hit : (collatzStep^[i]) (x+A*(2^(h+1)*t))=(collatzStep^[j]) (y+B*(2^(h+1)*t))) :
    (collatzStep^[i]) x=(collatzStep^[j]) y ∧ rate A x i h=rate B y j h := by
  rw [translate li,translate lj] at hit
  have low : (collatzStep^[i]) x<t :=
    ((height i x).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) li)
      (Nat.le_add_right ..))).trans_lt big
  have other : (collatzStep^[j]) y<t :=
    ((height j y).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) lj)
      (Nat.le_add_left ..))).trans_lt big
  have same := congrArg (· % t) hit
  simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt other] at same
  rw [same] at hit
  exact ⟨same,Nat.eq_of_mul_eq_mul_right (by omega : 0<t) (Nat.add_left_cancel hit)⟩

theorem Bounded.balanced (ok : Bounded A B x y) : Balanced A B x y := by
  obtain ⟨d,h,all⟩ := ok
  let s := 4^h*(x+y)+1
  have big : 4^h*(x+y)<2^d*s :=
    (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d))
  obtain ⟨i,li,j,lj,hit⟩ := all (2^(h+1)*s)
  rw [Nat.mul_left_comm (2^d)] at hit
  exact ⟨i,j,h,li,lj,recover li lj big hit⟩

theorem local_iff (A B x y : ℕ) : Bounded A B x y ↔ Fixed A B x y :=
  ⟨fun ok => ok.balanced.fixed,Fixed.bounded⟩

theorem fixed_iff (A B x y : ℕ) : Fixed A B x y ↔ Balanced A B x y :=
  ⟨fun ok => ok.bounded.balanced,Balanced.fixed⟩

/-- With no balanced meeting, one explicit small-step progression
misses every tested pair of clocks, for the entire tail in t. -/
theorem avoid (no : ¬Balanced A B x y) (big : 4^h*(x+y)<t) (li : i≤h) (lj : j≤h) :
    (collatzStep^[i]) (x+A*(2^(h+1)*t)) ≠ (collatzStep^[j]) (y+B*(2^(h+1)*t)) := by
  intro eq
  exact no ⟨i,j,h,li,lj,recover li lj big eq⟩

end CollatzMarks.PairMap
