import CollatzMarks.Mirror.Table

/-! The exact eighteen-odd shadow supplies a larger price than the
uniform inequality. Marked origins lose another halving at the start. -/
namespace CollatzMarks.Mirror
open Reverse
open private weight_le budget_growth from CollatzMarks.MovingWindow

/-- Choose the last r odd updates starting on the first of them. -/
theorem odd_suffix {t p r : ℕ} (hr : 0<r) (cap : r≤oddMoves p t) :
    ∃ i j, t=i+j ∧ ((collatzStep^[i]) p)%2=1 ∧
      oddMoves ((collatzStep^[i]) p) j=r := by
  induction t generalizing p with
  | zero => rw [oddMoves] at cap;omega
  | succ t ih =>
    by_cases enough : r≤oddMoves (collatzStep p) t
    · obtain ⟨i,j,tim,odd,ct⟩ := ih enough
      exact ⟨i+1,j,by omega,by rw [Function.iterate_succ_apply];exact odd,
        by rw [Function.iterate_succ_apply];exact ct⟩
    have start : oddMoves p (t+1)=oddUpdate p+oddMoves (collatzStep p) t := by
      rw [Nat.add_comm t 1,oddMoves_add];simp [oddMoves]
    refine ⟨0,t+1,by omega,?_,?_⟩
    · rw [Function.iterate_zero_apply];unfold oddUpdate at start;split at start <;> omega
    · rw [Function.iterate_zero_apply];unfold oddUpdate at start;split at start <;> omega

theorem expensive {x y u t : ℕ} (h : y+1=3^18*u) (hit : (collatzStep^[t]) x=4*y)
    (cnt : oddMoves x t=18) : 15*2^36*u ≤ 4*x := by
  have pos : 0<u := by by_contra! e;rw [show u=0 by omega,mul_zero] at h;omega
  obtain ⟨a,_,go,ct,eq⟩ := (opposite h).mp ⟨hit,cnt⟩
  have le := min_time go ct
  have cost := tiny go ct
  have lo := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2)
    (show 36≤t-18 by omega))
  have big := Nat.le_mul_of_pos_right (2^(t-18)) pos
  rw [Nat.mul_left_comm] at eq
  rw [show 15*2^36*u=15*(2^36*u) by ring]
  omega

private theorem mark_cost {p n j x b : ℕ} (big : 10≤n) (lt : p<n) (mark : p%12=5)
    (odd : x%2=1) (high : n≤x) (price : 4*3^(b+1)*n≤5*2^(b+1)*x)
    (endAt : (collatzStep^[j]) p=x) : b+3≤oddMoves p j := by
  have a : collatzStep p=3*p+1 := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  have second : (collatzStep^[2]) p=(3*p+1)/2 := by
    change collatzStep (collatzStep p)=_
    rw [a,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
  have charge : 5*weight ((collatzStep^[2]) p)≤4*n := by
    rw [second,weight,if_pos (by omega : (3*p+1)/2%2=0)]
    omega
  have one : oddMoves p 2=1 := by
    rw [oddMoves,oddMoves,oddMoves,Function.iterate_one,Function.iterate_zero_apply,a,
        oddUpdate,if_neg (by omega : ¬p%2=0),oddUpdate,if_pos (by omega : (3*p+1)%2=0)]
  by_contra! cheap
  have two : 2≤j := by
    by_contra! no
    interval_cases j <;> norm_num [a] at endAt <;> omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le two
  rw [oddMoves_add,one] at cheap
  have bound := budget_growth (by omega : oddMoves ((collatzStep^[2]) p) k ≤ b+1)
  rw [Nat.add_comm,Function.iterate_add_apply] at endAt
  rw [endAt,weight,if_neg (by omega : ¬x%2=0)] at bound
  have no : 5*2^(b+1)*(x+1)≤5*2^(b+1)*x := by
    calc
      _ = 5*(2^(b+1)*(x+1)) := Nat.mul_assoc ..
      _ ≤ 5*(3^(b+1)*weight ((collatzStep^[2]) p)) := Nat.mul_le_mul_left _ bound
      _ = 3^(b+1)*(5*weight ((collatzStep^[2]) p)) := by ring
      _ ≤ 3^(b+1)*(4*n) := Nat.mul_le_mul_left _ charge
      _ = 4*3^(b+1)*n := by ring
      _ ≤ _ := price
  exact (Nat.not_succ_le_self x) (Nat.le_of_mul_le_mul_left no (by positivity))

theorem toll {p n j x b : ℕ} (big : 10≤n) (lt : p<n)
    (odd : x%2=1) (high : n≤x) (base : 3^b*n≤2^b*x)
    (mark : 4*3^(b+1)*n≤5*2^(b+1)*x)
    (endAt : (collatzStep^[j]) p=x) :
    b+1≤oddMoves p j ∧ (p%12=5 → b+3≤oddMoves p j) := by
  refine ⟨?_,fun h => mark_cost big lt h odd high mark endAt⟩
  by_contra! cheap
  have bound := budget_growth (by omega : oddMoves p j ≤ b)
  rw [endAt,weight,if_neg (by omega : ¬x%2=0)] at bound
  have le : weight p≤n := (weight_le p).trans (by omega)
  have no := bound.trans ((Nat.mul_le_mul_left _ le).trans base)
  exact (Nat.not_succ_le_self x) (Nat.le_of_mul_le_mul_left no (by positivity))

theorem prefix_cost {p n j x : ℕ} (big : 10≤n) (lt : p<n)
    (odd : x%2=1) (high : 2^22*n≤x) (endAt : (collatzStep^[j]) p=x) :
    38≤oddMoves p j ∧ (p%12=5 → 40≤oddMoves p j) := by
  exact toll (b:=37) big lt odd (by norm_num at high;omega)
    (by norm_num at high ⊢;omega) (by norm_num at high ⊢;omega) endAt

end CollatzMarks.Mirror
