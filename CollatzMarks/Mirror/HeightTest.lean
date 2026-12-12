import CollatzMarks.Mirror.Residue

/-! Multiply by two at every ordinary step. Each odd update then
costs a factor of six. The additive term is bounded using the
compulsory halving immediately after every odd update. -/
namespace CollatzMarks.Mirror
open Reverse
open private weight_le budget_growth from CollatzMarks.MovingWindow

private def bonus (k y : ℕ) := if y%2=0 then 2*2^k else 2^k

private theorem rough (x t : ℕ) :
    let k := oddMoves x t
    let y := (collatzStep^[t]) x
    2^t*y ≤ 6^k*x + 2^t*bonus k y := by
  induction t with
  | zero => simp [oddMoves]
  | succ t ih =>
    let k := oddMoves x t
    let y := (collatzStep^[t]) x
    change 2^t*y ≤ 6^k*x+2^t*bonus k y at ih
    dsimp only
    rw [oddMoves,Function.iterate_succ_apply']
    change 2^(t+1)*collatzStep y≤6^(k+oddUpdate y)*x+2^(t+1)*bonus (k+oddUpdate y) (collatzStep y)
    by_cases even : y%2=0
    · have b : bonus k (collatzStep y)≥2^k := by unfold bonus;split <;> omega
      rw [oddUpdate,if_pos even,add_zero]
      have eq : 2*collatzStep y=y := by rw [collatzStep,if_pos (Nat.even_iff.mpr even)];omega
      rw [pow_succ,Nat.mul_assoc,eq]
      rw [bonus,if_pos even] at ih
      apply ih.trans
      rw [Nat.mul_assoc (2^t) 2]
      exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 b))
    · have eq : collatzStep y=3*y+1 := by rw [collatzStep,if_neg (mt Nat.even_iff.mp even)]
      rw [oddUpdate,if_neg even,eq,bonus,if_pos (by omega : (3*y+1)%2=0)]
      rw [bonus,if_neg even] at ih
      have cost : 6*2^k+2≤2*(2*2^(k+1)) := by
        rw [pow_succ];have := Nat.two_pow_pos k;omega
      calc
        _ = 6*(2^t*y)+2*2^t := by rw [pow_succ];ring
        _ ≤ 6*(6^k*x+2^t*2^k)+2*2^t := Nat.add_le_add (Nat.mul_le_mul_left _ ih) le_rfl
        _ = 6^(k+1)*x+2^t*(6*2^k+2) := by rw [pow_succ];ring
        _ ≤ 6^(k+1)*x+2^t*(2*(2*2^(k+1))) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _
        _ = _ := by rw [pow_succ 2 t,Nat.mul_assoc]

/-- An inverse residue failure and a scaled height lower bound
combine into a lower bound on the ordinary suffix's input. -/
theorem costly {t x k b f z price : ℕ} (hit : (collatzStep^[t]) x=z)
    (ct : oddMoves x t=k) (modEq : z ≡ b [MOD 2*3^k]) (no : possible f b k=false)
    (height : 6^k*price ≤ 2^(f+1)*(z-2*2^k)) : price≤x := by
  have low : f+1≤t := by
    by_contra! small
    rw [passes (by omega : t≤f) ct (hit.symm ▸ modEq)] at no
    contradiction
  have main := rough x t
  dsimp only at main
  rw [hit,ct] at main
  have hi : bonus k z ≤ 2*2^k := by unfold bonus;split <;> omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<6^k by positivity)
  apply height.trans
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) low)).trans
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left (2^t) hi
  omega

end CollatzMarks.Mirror
