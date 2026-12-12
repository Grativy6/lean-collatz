import CollatzMarks.Alternates.Forced

/-! An ordinary backward path of fixed time and odd count. Lift
the result by a free index without redoing the enumeration. -/
namespace CollatzMarks.Alternates
open Reverse Mirror

def roots : ℕ → ℕ → ℕ → List ℕ
  | 0,b,k => if k=0 then [b] else []
  | t+1,b,k =>
    if k=0 then [2^(t+1)*b]
    else if t+2<2*k ∨ b%3=0 then []
    else roots t (2*b) k ++ (if b%6=4 then roots t (b/3) (k-1) else [])

private theorem no_odd {x j : ℕ} (h : oddMoves x j=0) :
    2^j*(collatzStep^[j]) x=x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [oddMoves] at h
    have e : (collatzStep^[j]) x%2=0 := by unfold oddUpdate at h;split at h <;> omega
    rw [Function.iterate_succ_apply',pow_succ,Nat.mul_assoc,collatzStep,if_pos (Nat.even_iff.mpr e),
      show 2*((collatzStep^[j]) x/2)=(collatzStep^[j]) x by omega]
    exact ih (by omega)

theorem lift {x j k b v : ℕ} (endAt : (collatzStep^[j]) x=b+3^k*(2*v))
    (ct : oddMoves x j=k) :
    ∃ w∈roots j b k, x=w+2^(j-k)*(2*v) := by
  induction j generalizing b v k with
  | zero =>
    rw [oddMoves] at ct
    subst k
    exact ⟨b,by simp [roots],by simpa using endAt⟩
  | succ j ih =>
    by_cases stop : k=0
    · rw [stop] at ct endAt ⊢
      have e := no_odd ct
      rw [endAt,pow_zero,one_mul,Nat.mul_add] at e
      exact ⟨2^(j+1)*b,by simp [roots],e.symm⟩
    have modEq : (collatzStep^[j+1]) x ≡ b [MOD 2*3^k] := by
      rw [endAt,Nat.mul_left_comm,←Nat.mul_assoc]
      exact Nat.add_mul_mod_self_left ..
    have pass := passes le_rfl ct modEq
    rw [possible,if_neg stop] at pass
    have good : ¬(j+2<2*k ∨ b%3=0) := by intro h;rw [if_pos h] at pass;contradiction
    rw [roots,if_neg stop,if_neg good]
    rw [oddMoves] at ct
    rw [Function.iterate_succ_apply'] at endAt
    let z := (collatzStep^[j]) x
    change collatzStep z=_ at endAt
    change oddMoves x j+oddUpdate z=k at ct
    by_cases even : z%2=0
    · rw [collatzStep,if_pos (Nat.even_iff.mpr even)] at endAt
      rw [oddUpdate,if_pos even,add_zero] at ct
      have prev : (collatzStep^[j]) x=2*b+3^k*(2*(2*v)) := by
        change z=_
        rw [Nat.mul_left_comm (3^k) 2];omega
      obtain ⟨w,member,eq⟩ := ih prev ct
      refine ⟨w,List.mem_append_left _ member,?_⟩
      have cap := moves_le x j
      rw [show j+1-k=j-k+1 by omega,pow_succ,Nat.mul_assoc,eq]
    rw [collatzStep,if_neg (mt Nat.even_iff.mp even)] at endAt
    rw [oddUpdate,if_neg even] at ct
    have a : 3^k=3*3^(k-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤k)]
    rw [a,Nat.mul_assoc] at endAt
    have res : b%6=4 := by
      have div : 2∣3^(k-1)*(2*v) := dvd_mul_of_dvd_right (dvd_mul_right ..) _
      omega
    have prev : (collatzStep^[j]) x=b/3+3^(k-1)*(2*v) := by change z=_;omega
    obtain ⟨w,member,eq⟩ := ih prev (by omega : oddMoves x j=k-1)
    rw [if_pos res]
    exact ⟨w,List.mem_append_right _ member,by rw [show j+1-k=j-(k-1) by omega,eq]⟩

end CollatzMarks.Alternates
