import CollatzMarks.ReverseMinimum

/-! A second integer path for a late first meeting. It has the same
halvings as the original suffix. Its odd rule subtracts one, so the
two additive terms cancel exactly. -/
namespace CollatzMarks.Mirror
open Reverse

def minusStep (a : ℕ) := if a%2=0 then a/2 else 3*a-1

def count (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => oddUpdate a + count (minusStep a) j

theorem count_le (a j : ℕ) : count a j≤j := by
  induction j generalizing a with
  | zero => exact le_rfl
  | succ j ih =>
    have h := ih (minusStep a)
    rw [count,oddUpdate];split <;> omega

theorem end_count (a j : ℕ) :
    count a (j+1)=count a j+oddUpdate ((minusStep^[j]) a) := by
  induction j generalizing a with
  | zero => simp [count]
  | succ j ih => rw [count,ih,count,Function.iterate_succ_apply,Nat.add_assoc]

theorem moves_le (x t : ℕ) : oddMoves x t≤t := by
  induction t with
  | zero => exact le_rfl
  | succ j h => rw [oddMoves,oddUpdate];split <;> omega

/-- Given the endpoint sum, reconstruct the opposite path backwards. -/
theorem lift {t x b u : ℕ} (ok : 3≤b) (par : 2∣u)
    (eq : (collatzStep^[t]) x+b=3^(oddMoves x t)*u) :
    ∃ a, 3≤a ∧ (minusStep^[t]) a=b ∧ count a t=oddMoves x t ∧
      x+a=2^(t-oddMoves x t)*u := by
  induction t generalizing b u with
  | zero => exact ⟨b,ok,rfl,rfl,by simpa [oddMoves] using eq⟩
  | succ j ih =>
    let z := (collatzStep^[j]) x
    rw [Function.iterate_succ_apply',oddMoves] at eq
    change collatzStep z+b=3^(oddMoves x j+oddUpdate z)*u at eq
    have cap := moves_le x j
    by_cases h : z%2=0
    · rw [collatzStep,if_pos (Nat.even_iff.mpr h),oddUpdate,if_pos h,add_zero] at eq
      have prev : z+2*b=3^(oddMoves x j)*(2*u) := by rw [Nat.mul_left_comm,←eq];omega
      obtain ⟨a,ha,hit,cnt,sum⟩ := ih (by omega : 3≤2*b) (dvd_mul_right 2 u) prev
      refine ⟨a,ha,?_,?_,?_⟩
      · rw [Function.iterate_succ_apply',hit];simp [minusStep]
      · rw [end_count,hit,cnt,oddMoves]
        change _ = _+oddUpdate z
        simp [oddUpdate,h]
      · rw [oddMoves,show oddUpdate ((collatzStep^[j]) x)=0 from if_pos h]
        rw [add_zero,show j+1-oddMoves x j=j-oddMoves x j+1 by omega,pow_succ,Nat.mul_assoc,sum]
    · rw [collatzStep,if_neg (mt Nat.even_iff.mp h),oddUpdate,if_neg h,pow_succ,Nat.mul_right_comm] at eq
      let c := (b+1)/3
      have prev : z+c=3^(oddMoves x j)*u := by unfold c;omega
      have even := dvd_mul_of_dvd_right par (3^(oddMoves x j))
      have co : c%2=1 := by unfold c;omega
      have cb : 3*c-1=b := by unfold c;omega
      obtain ⟨a,ha,hit,cnt,sum⟩ := ih (by omega : 3≤c) par prev
      refine ⟨a,ha,?_,?_,?_⟩
      · rw [Function.iterate_succ_apply',hit];simp [minusStep,co,cb]
      · rw [end_count,hit,cnt,oddMoves]
        change _ = _+oddUpdate z
        simp [oddUpdate,h,co]
      · rw [oddMoves,show oddUpdate ((collatzStep^[j]) x)=1 from if_neg h,
          Nat.add_sub_add_right]
        exact sum

/-- Conversely a negative trajectory and the sum at its start
determine an actual positive suffix, with the same odd count. -/
theorem realize {t x a u : ℕ} (par : 2∣u)
    (eq : x+a=2^(t-count a t)*u) :
    (collatzStep^[t]) x+(minusStep^[t]) a=3^(count a t)*u ∧
    oddMoves x t=count a t := by
  induction t generalizing x a u with
  | zero => exact ⟨by simpa [count] using eq,rfl⟩
  | succ j ih =>
    have cap := count_le (minusStep a) j
    have step : oddMoves x (j+1)=oddUpdate x + oddMoves (collatzStep x) j := by
      rw [Nat.add_comm j 1,oddMoves_add]
      simp [oddMoves]
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,step,count]
    rw [count] at eq
    have even := dvd_mul_of_dvd_right par (2^(j+1-(oddUpdate a+count (minusStep a) j)))
    by_cases h : a%2=0
    · have hx : x%2=0 := by omega
      rw [show oddUpdate a=0 from if_pos h,zero_add,
        show j+1-count (minusStep a) j=j-count (minusStep a) j+1 by omega,
        pow_succ',Nat.mul_assoc] at eq
      rw [show oddUpdate a=0 from if_pos h,show oddUpdate x=0 from if_pos hx,zero_add,zero_add]
      exact ih par (by
        rw [collatzStep,if_pos (Nat.even_iff.mpr hx)]
        have e : minusStep a=a/2 := if_pos h
        omega)
    · have hx : x%2≠0 := by omega
      rw [show oddUpdate a=1 from if_neg h,Nat.add_comm 1,Nat.add_sub_add_right] at eq
      have prev : collatzStep x+minusStep a=2^(j-count (minusStep a) j)*(3*u) := by
        rw [Nat.mul_left_comm,←eq,collatzStep,if_neg (mt Nat.even_iff.mp hx),minusStep,if_neg h]
        omega
      rw [show oddUpdate a=1 from if_neg h,show oddUpdate x=1 from if_neg hx]
      obtain ⟨out,cc⟩ := ih (dvd_mul_of_dvd_right par 3) prev
      rw [cc,out,Nat.add_comm 1,pow_succ,Nat.mul_assoc]
      exact ⟨rfl,rfl⟩

end CollatzMarks.Mirror
