import CollatzMarks.AfterTurn.Line

/-! Reaching 2 modulo 3 rules out a final unpaired odd move. The
fastest possible rise then either attains equality or loses a full
factor of 3/2. -/
namespace CollatzMarks.AfterTurn

variable {p v d j y : ℕ}

theorem fastest (res : y%3=2) (le : j≤2*d) (hit : (collatzStep^[j]) p=y) :
    (j=2*d ∧ 2^d*(y+1)=3^d*(p+1)) ∨
      3*(2^d*(y+1))≤2*(3^d*(p+1)) := by
  induction j using Nat.strong_induction_on generalizing p d with
  | h j ih =>
    cases j with
    | zero =>
      change p=y at hit
      subst p
      cases d with
      | zero => exact .inl ⟨rfl,rfl⟩
      | succ d =>
        right
        have := Nat.mul_le_mul_right (y+1) (Nat.pow_le_pow_left (by decide : 2≤3) d)
        rw [pow_succ',pow_succ' 3,Nat.mul_assoc 2 (2^d),Nat.mul_assoc 3 (3^d)]
        omega
    | succ j =>
      by_cases even : p%2=0
      · have side : p≠0 := by
          intro zero
          subst p
          have fixed : (collatzStep^[j+1]) 0=0 :=
            Function.iterate_fixed (by decide : collatzStep 0=0) _
          omega
        rw [Function.iterate_succ_apply,collatzStep,if_pos (Nat.even_iff.mpr even)] at hit
        have bound : 2^d*(y+1)≤3^d*(p/2+1) := by
          rcases ih j (by omega) (by omega : j≤2*d) hit with z|z <;> omega
        right
        calc
          _ ≤ 3*(3^d*(p/2+1)) := Nat.mul_le_mul_left _ bound
          _ = 3^d*(3*(p/2+1)) := by ring
          _ ≤ 3^d*(2*(p+1)) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
      cases j with
      | zero =>
        change collatzStep p=y at hit
        rw [collatzStep,if_neg (by rwa [Nat.even_iff])] at hit
        omega
      | succ j =>
        cases d with
        | zero => omega
        | succ d =>
          have pair : (collatzStep^[2]) p=(3*p+1)/2 := by
            change collatzStep (collatzStep p)=_
            rw [show collatzStep p=3*p+1 by simp [collatzStep,Nat.even_iff,even],
              collatzStep,if_pos (by rw [Nat.even_iff];omega)]
          rw [show j+1+1=j+2 by omega,Function.iterate_add_apply,pair] at hit
          have paid : 3^(d+1)*(p+1)=2*(3^d*((3*p+1)/2+1)) := by
            rw [pow_succ,Nat.mul_assoc,
              show 3*(p+1)=2*((3*p+1)/2+1) by omega,Nat.mul_left_comm]
          rw [paid,pow_succ' 2,Nat.mul_assoc 2 (2^d)]
          rcases ih j (by omega) (by omega : j≤2*d) hit with z|z <;> omega

def offer (v : ℕ) := 27*v+6

/-- The earlier rise on the offered path sets its minimum clock.
Equality also pins down the actual input p. -/
theorem price (small : p<start v) (res : y%3=2)
    (endpt : 2^d*(y+1)=3^d*(offer v+1)) (le : j≤2*d)
    (hit : (collatzStep^[j]) p=y) : j=2*d ∧ p=offer v := by
  rcases fastest res le hit with ⟨t,eq⟩|loss
  · rw [endpt] at eq
    have := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^d) eq
    exact ⟨t,by omega⟩
  rw [endpt,Nat.mul_left_comm 3 (3^d),Nat.mul_left_comm 2 (3^d)] at loss
  have := Nat.le_of_mul_le_mul_left loss (by positivity : 0<3^d)
  unfold offer start at *
  omega

end CollatzMarks.AfterTurn
