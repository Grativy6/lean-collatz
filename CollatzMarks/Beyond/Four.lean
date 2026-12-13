import CollatzMarks.Beyond.Join

/-! The first four ordinary steps after the repeated blocks
admit no visitor at the specified price. At the third step
the only new odd predecessor is a multiple of three. -/
namespace CollatzMarks.Beyond
open Entrance Reverse ExitBudget
variable {n t x d j y : ℕ}

theorem tall (chain : Chain n (pairs (t+3)) x) : 6*n<x ∧ x%3=1 := by
  have eq := scale chain
  have div := dvd_mul_of_dvd_left (dvd_pow (by decide : 3∣243)
    (show t+3≠0 by omega)) (code n)
  rw [←eq] at div
  have three := ((by decide : Nat.Coprime 3 2).pow_right (7*(t+3))).dvd_of_dvd_mul_left div
  have rate : 6*2^(7*(t+3))≤243^(t+3) := by
    rw [Nat.mul_add 7,pow_add,pow_add 243,Nat.mul_comm (2^(7*t)),
      ←Nat.mul_assoc,Nat.mul_comm (243^t),pow_mul 2 7 t]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide : 2^7≤243) t)
  have bound : 6*code n≤code x := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (7*(t+3)))
    rw [eq,←Nat.mul_assoc,Nat.mul_comm _ 6]
    exact Nat.mul_le_mul_right _ rate
  unfold code at three bound;omega

theorem forward (odd : x%16=5) (i : ℕ) (limit : i≤4) :
    (collatzStep^[1+i]) x=(3*x+1)/2^i ∧ oddMoves x (1+i)=1 := by
  have base : collatzStep x=3*x+1 := by rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  induction i with
  | zero => simp [oddMoves,oddUpdate,base,show x%2=1 by omega]
  | succ i ih =>
    obtain ⟨go,fee⟩ := ih (by omega)
    have even : (3*x+1)/2^i%2=0 := by
      have small : i≤3 := by omega
      interval_cases i <;> norm_num <;> omega
    rw [←Nat.add_assoc,Function.iterate_succ_apply',oddMoves,go,fee,oddUpdate,if_pos even,
      collatzStep,if_pos (Nat.even_iff.mpr even),Nat.div_div_eq_div_mul,pow_succ,add_zero]
    exact ⟨rfl,rfl⟩

theorem original (chain : Chain n (pairs t) x) (rem : x%16=5)
    (i : ℕ) (le : i≤4) :
    (collatzStep^[12*t+1+i]) n=(3*x+1)/2^i ∧ oddMoves n (12*t+1+i)=5*t+1 := by
  obtain ⟨go,paid⟩ := scaled chain
  unfold exitAt at go
  obtain ⟨last,fee⟩ := forward rem i le
  rw [Nat.add_assoc,oddMoves_add,paid,go,fee,Nat.add_comm (12*t),Function.iterate_add_apply,
    go,last]
  exact ⟨rfl,rfl⟩

theorem four_band (chain : Chain n (pairs (t+3)) x)
    (ok : Band n n d 8 8) (rem : x%16=5) : Clear n d (12*(t+3)+4) := by
  have band := (pairs_paid _).carry chain ok
  rw [(lengths _).1] at band
  obtain ⟨go,bill⟩ := scaled chain
  have clear := band.next_pair go bill (by omega)
  obtain ⟨above,mod⟩ := tall chain
  obtain ⟨first,fee⟩ := original chain rem 1 (by decide)
  have lower : n≤(x-1)/4 := by omega
  have barrier : ¬Sender n ((x-1)/4) (5*(t+3)+d) := no_three (by omega) lower
  rw [clear_iff] at clear
  rw [show 12*(t+3)+2=12*(t+3)+1+1 by omega,first,fee] at clear
  have three : Clear n d (12*(t+3)+1+2) := by
    obtain ⟨next,paid⟩ := original chain rem 2 (by decide)
    rw [clear_iff,next,paid]
    rintro ⟨p,pos,lt,hit⟩
    have no : ¬AtCost p ((x-1)/4) (5*(t+3)+d) := fun e => barrier ⟨p,pos,lt,e⟩
    have prev : ¬AtCost p ((3*x+1)/2) (5*(t+3)+d+1) :=
      fun e => clear ⟨p,pos,lt,by rwa [show 5*(t+3)+1+d=5*(t+3)+d+1 by omega]⟩
    rw [show (3*x+1)/2=2*(3*((x-1)/4)+1) by omega] at prev
    rw [show (3*x+1)/2^2=3*((x-1)/4)+1 by omega,
      show 5*(t+3)+1+d=5*(t+3)+d+1 by omega] at hit
    exact (blocks lt).mp (((blocks lt).mpr no).join ((blocks lt).mpr prev) lower) hit
  have last : (collatzStep^[12*(t+3)+1+2]) n=2*((3*x+1)/8) := by
    rw [(original chain rem 2 (by decide)).1];omega
  exact (even_next last (by omega) (.inr (by omega))).mpr three

theorem through_four (chain : Chain n (pairs (t+3)) x)
    (tag : n%3^d≤1) (rem : x%16=5) : Clear n d (12*(t+3)+4) :=
  four_band chain (initial chain.head tag (by decide)) rem

end CollatzMarks.Beyond
