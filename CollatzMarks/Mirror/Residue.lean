import CollatzMarks.Mirror.Height

/-! A fixed number of ordinary steps leaves a finite test on the
target's low ternary digits and parity. The starting number is free. -/
namespace CollatzMarks.Mirror
open Reverse

private theorem after_odd {x : ℕ} (h : x%2≠0) :
    oddUpdate (collatzStep x)=0 := by
  rw [collatzStep,if_neg (mt Nat.even_iff.mp h),oddUpdate,if_pos (by omega : (3*x+1)%2=0)]

theorem spacing (x t : ℕ) : 2*oddMoves x t + oddUpdate ((collatzStep^[t]) x) ≤ t+1 := by
  induction t with
  | zero => rw [oddMoves,oddUpdate];split <;> decide
  | succ t ih =>
    rw [oddMoves,Function.iterate_succ_apply']
    let z := (collatzStep^[t]) x
    change 2*(oddMoves x t+oddUpdate z)+oddUpdate (collatzStep z)≤_
    change 2*oddMoves x t+oddUpdate z≤_ at ih
    by_cases h : z%2=0
    · rw [oddUpdate,if_pos h,oddUpdate];split <;> omega
    rw [after_odd h]
    rw [oddUpdate,if_neg h] at ih ⊢
    omega

/-- True allows a path to the residue with exactly k odd updates
and at most f steps. Only the negative direction is needed. -/
def possible : ℕ → ℕ → ℕ → Bool
  | 0, _, k => k==0
  | f+1, b, k =>
      if k=0 then true
      else if f+2<2*k ∨ b%3=0 then false
      else (b%6==4 && possible f (b/3) (k-1)) || possible f (2*b) k

theorem passes {x t f k b : ℕ} (le : t≤f) (ct : oddMoves x t=k)
    (matchEnd : (collatzStep^[t]) x ≡ b [MOD 2*3^k]) :
    possible f b k=true := by
  induction f generalizing t k b with
  | zero =>
    rw [show t=0 by omega,oddMoves] at ct
    simp [possible,←ct]
  | succ f ih =>
    by_cases zero : k=0
    · simp [possible,zero]
    have valid := spacing x t
    have low : ¬f+2<2*k := by omega
    have six : (collatzStep^[t]) x%6=b%6 :=
      matchEnd.of_dvd (Nat.mul_dvd_mul (dvd_refl 2) (pow_dvd_pow 3 (show 1≤k by omega)))
    cases t with
    | zero => rw [oddMoves] at ct;omega
    | succ t =>
      rw [Function.iterate_succ_apply'] at matchEnd six
      rw [oddMoves] at ct
      let y := (collatzStep^[t]) x
      change collatzStep y ≡ b [MOD 2*3^k] at matchEnd
      change collatzStep y%6=b%6 at six
      change oddMoves x t+oddUpdate y=k at ct
      have unit : b%3≠0 := by
        intro dv
        have all {j : ℕ} (p : ((collatzStep^[j]) x)%3=0) : oddMoves x j=0 := by
          induction j with
          | zero => rfl
          | succ j later =>
            rw [Function.iterate_succ_apply',collatzStep] at p
            split at p
            · rename_i even;rw [Nat.even_iff] at even
              rw [oddMoves,later (by omega),oddUpdate,if_pos even]
            omega
        exact zero (ct.symm.trans (all (j:=t+1) (by rw [Function.iterate_succ_apply'];change collatzStep y%3=0;omega)))
      rw [possible,if_neg zero,if_neg (not_or_intro low unit),Bool.or_eq_true]
      by_cases even : y%2=0
      · right
        rw [oddUpdate,if_pos even,add_zero] at ct
        apply ih (by omega : t≤f) ct
        have twice := matchEnd.mul_left 2
        rw [collatzStep,if_pos (Nat.even_iff.mpr even),show 2*(y/2)=y by omega] at twice
        exact twice
      · left
        rw [collatzStep,if_neg (mt Nat.even_iff.mp even)] at six matchEnd
        rw [oddUpdate,if_neg even] at ct
        have grade : b%6=4 := by omega
        rw [grade,beq_self_eq_true,Bool.true_and]
        apply ih (by omega : t≤f) (by omega : oddMoves x t=k-1)
        have shift : 3*y+1 ≡ 3*(b/3)+1 [MOD 3*(2*3^(k-1))] := by
          rw [show 3*(b/3)+1=b by omega,show 3*(2*3^(k-1))=2*3^k by
            rw [Nat.mul_left_comm,←pow_succ',Nat.sub_add_cancel (by omega : 1≤k)]]
          exact matchEnd
        exact Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ)≠0) (Nat.ModEq.add_right_cancel' 1 shift)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem blocked : possible 71 1486144995800 25=false := by decide +kernel

end CollatzMarks.Mirror
