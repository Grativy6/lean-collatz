import CollatzMarks.Mirror.Charge
import CollatzMarks.Rewind

/-! A first intersection strictly inside an odd run must be a merger
at its even observation, never at the subsequent halving. -/
namespace CollatzMarks.Mirror
open Reverse

def fresh (w p i j : ℕ) :=
  (collatzStep^[i]) w=(collatzStep^[j]) p ∧
    ∀ a < i, ∀ b≤j, (collatzStep^[a]) w≠(collatzStep^[b]) p

theorem row {w r : ℕ} (long : 2^r∣w+1) :
    2^r*((collatzStep^[2*r]) w+1)=3^r*(w+1) := by
  obtain ⟨u,fac⟩ := long
  have up : 0<u := by by_contra! bad;rw [show u=0 by omega,mul_zero] at fac;omega
  have bal : 2^r*(3^r*u-1+1)=3^r*(w+1) := by
    rw [Nat.sub_add_cancel (by positivity : 0<3^r*u),fac,Nat.mul_left_comm]
  rw [Rewind.through_odds bal]
  exact bal

theorem branch {w h : ℕ} (long : 2^(h+1)∣w+1) :
    let z := (collatzStep^[2*h]) w
    let y := (collatzStep^[2*(h+1)]) w
    z%2=1 ∧ 3*z+1=2*y ∧ (collatzStep^[2*h+1]) w=2*y ∧ y%3=2 := by
  intro z y
  have l := row ((pow_dvd_pow 2 (Nat.le_succ h)).trans long)
  have r := row long
  have scale : 2*(y+1)=3*(z+1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h)
    rw [←Nat.mul_assoc,←pow_succ,Nat.mul_left_comm (2^h) 3]
    rw [show 2^(h+1)*(y+1)=3^(h+1)*(w+1) from r,show 2^h*(z+1)=3^h*(w+1) from l,
      pow_succ',Nat.mul_assoc]
  have odd : z%2=1 := by omega
  refine ⟨odd,by omega,?_,by omega⟩
  rw [Function.iterate_succ_apply']
  change collatzStep z=_
  rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  omega

theorem enter {w n h p j : ℕ} (large : n≤w) (small : p<n)
    (long : 2^(h+1)∣w+1) (first : fresh w p (2*h+1) j) :
    fits n w (h+1) (oddMoves p j) ∧ ∃ b, j=b+1 ∧
      (collatzStep^[b]) p=4*(collatzStep^[2*(h+1)]) w ∧ oddMoves p b=oddMoves p j := by
  obtain ⟨_,prev,hit,_⟩ := branch long
  have toY := first.1.symm.trans hit
  have pay := alternative large small (row long) prev toY
  rcases pay with ⟨i,e,enc⟩|ok
  · exact False.elim (first.2 _ (Nat.lt_succ_self _) i (by omega) enc.symm)
  refine ⟨ok,?_⟩
  cases j with
  | zero =>
    have := ok.1
    rw [oddMoves] at this
    omega
  | succ j =>
    refine ⟨j,rfl,?_⟩
    rw [Function.iterate_succ_apply',collatzStep] at toY
    split at toY
    · rename_i even
      rw [Nat.even_iff] at even
      rw [oddMoves,oddUpdate,if_pos even,add_zero]
      exact ⟨by omega,rfl⟩
    exact False.elim (first.2 _ (Nat.lt_succ_self _) j (by omega) (by omega))

theorem no_halving {w p h j : ℕ} (small : p<w)
    (long : 2^(h+1)∣w+1) : ¬fresh w p (2*(h+1)) j := by
  intro first
  obtain ⟨_,_,atEven,res⟩ := branch long
  have bal := row long
  have hit := first.1.symm
  cases j with
  | zero =>
    have ge := Nat.mul_le_mul_right (w+1) (Nat.pow_le_pow_left (by decide : 2≤3) (h+1))
    rw [←bal] at ge
    have := Nat.le_of_mul_le_mul_left ge (Nat.two_pow_pos _)
    rw [Function.iterate_zero_apply] at hit
    omega
  | succ j =>
    apply first.2 (2*h+1) (by omega) j (by omega)
    rw [atEven]
    rw [Function.iterate_succ_apply',collatzStep] at hit
    split at hit
    · rename_i even; rw [Nat.even_iff] at even;omega
    omega

theorem first_cost {w n p i j d : ℕ} (large : n≤w) (small : p<n)
    (long : 2^d∣w+1) (pos : 0 < i) (inRun : i≤2*d) (first : fresh w p i j) :
    ∃ r, 1≤r ∧ r≤d ∧ i+1=2*r ∧ fits n w r (oddMoves p j) := by
  let h := (i-1)/2
  have pre := (pow_dvd_pow 2 (show h+1≤d by unfold h;omega)).trans long
  by_cases even : i=2*(h+1)
  · rw [even] at first
    exact False.elim (no_halving (lt_of_lt_of_le small large) pre first)
  have eq : i=2*h+1 := by unfold h at *;omega
  rw [eq] at first
  exact ⟨h+1,by omega,by omega,by omega,(enter large small pre first).1⟩

end CollatzMarks.Mirror
