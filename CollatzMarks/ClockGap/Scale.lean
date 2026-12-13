import CollatzMarks.ClockGap.Clocks

/-! A meeting at fixed ordinary clocks can persist on a full
arithmetic subprogression only if its two affine slopes agree.
Read those slopes directly from the odd-update counts. -/
namespace CollatzMarks.ClockGap
open Reverse
variable {a b n i j p q : ℕ}

theorem shifted (i n q : ℕ) :
    (collatzStep^[i]) (2^i*q+n)=6^oddMoves n i*q+(collatzStep^[i]) n := by
  induction i generalizing n q with
  | zero => simp [oddMoves]
  | succ i ih =>
    have cost : oddMoves n (i+1)=oddUpdate n+oddMoves (collatzStep n) i := by
      rw [Nat.add_comm,oddMoves_add,Function.iterate_one,oddMoves]
      simp [oddMoves]
    rw [cost,pow_add 6,Function.iterate_succ_apply,Function.iterate_succ_apply collatzStep i n,
      pow_succ',Nat.mul_assoc]
    by_cases even : n%2=0
    · have h : collatzStep (2*(2^i*q)+n)=2^i*q+collatzStep n := by
        simp only [collatzStep,Nat.even_iff];split_ifs <;> omega
      rw [h,ih,oddUpdate,if_pos even,pow_zero,Nat.one_mul]
    have h : collatzStep (2*(2^i*q)+n)=2^i*(6*q)+collatzStep n := by
      rw [show 2^i*(6*q)=6*(2^i*q) by ring]
      simp only [collatzStep,Nat.even_iff];split_ifs <;> omega
    rw [h,ih,oddUpdate,if_neg even]
    ring

private theorem powers {a b c d : ℕ}
    (eq : 3^a*2^b=3^c*2^d) : a=c ∧ b=d := by
  have le {u v j k : ℕ} (h : 3^u*2^j=3^v*2^k) : u≤v := by
    have dv : 3^u∣3^v*2^k := h ▸ dvd_mul_right _ _
    have tri := (((by decide : Nat.Coprime 3 2).pow_left u).pow_right k).dvd_of_dvd_mul_right dv
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1<3)).mp tri
  have same := Nat.le_antisymm (le eq) (le eq.symm)
  subst c
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^a) eq
  exact ⟨rfl,(Nat.pow_right_injective (by decide : 2≤2)) this⟩

theorem slopes :
    6^a*(2^j*8957952)=6^b*(2^i*6291456) ↔ j=i+15 ∧ b=a+6 := by
  constructor
  · intro eq
    have key : 3^(a+7)*2^(a+j+12)=3^(b+1)*2^(b+i+21) := by
      rw [show (6:ℕ)=3*2 by decide,mul_pow,mul_pow] at eq
      calc
        _ = 3^a*2^a*(2^j*8957952) := by simp only [pow_add];ring
        _ = _ := eq
        _ = _ := by simp only [pow_add];ring
    have := powers key;omega
  rintro ⟨rfl,rfl⟩
  rw [pow_add 2,pow_add 6];ring

end CollatzMarks.ClockGap
