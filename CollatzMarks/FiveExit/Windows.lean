import CollatzMarks.FiveExit.First

/-! In this family the original path halves five times on
the approach to the delayed contact. Two intermediate checkpoints
are high enough to apply the same estimate at fewer repeats. -/
namespace CollatzMarks.FiveExit
open Beyond Entrance Reverse
variable {n k x d i : ℕ}

def last (x : ℕ) := 9*(x/1024)+4

theorem near (chain : Chain n (pairs k) x) (tag : x%1024=453)
    (le : i≤5) :
    (collatzStep^[12*k+7+i]) n=2^(5-i)*last x ∧
      oddMoves n (12*k+7+i)=A k := by
  induction i with
  | zero =>
    have rem : x%32=5 := by omega
    obtain ⟨go,fee⟩ := original_clock chain rem
    have odd : (6*(x/32)+1)%2=1 := by omega
    have first : collatzStep (6*(x/32)+1)=18*(x/32)+4 := by
      rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)];omega
    rw [show 12*k+7+0=12*k+5+2 by omega,oddMoves_add,go,fee,
      Nat.add_comm (12*k+5),Function.iterate_add_apply,go]
    have two : (collatzStep^[2]) (6*(x/32)+1)=9*(x/32)+2 := by
      change collatzStep (collatzStep _)=_
      rw [first,collatzStep,if_pos (by rw [Nat.even_iff];omega)];omega
    rw [two]
    refine ⟨by unfold last;omega,?_⟩
    have count : oddMoves (6*(x/32)+1) 2=1 := by
      simp [oddMoves,oddUpdate,odd,first,show (18*(x/32)+4)%2=0 by omega]
    rw [count];rfl
  | succ i ih =>
    obtain ⟨go,fee⟩ := ih (by omega)
    rw [←Nat.add_assoc,Function.iterate_succ_apply',oddMoves,go,fee,
      show 5-i=5-(i+1)+1 by omega,pow_succ',Nat.mul_assoc]
    simp [collatzStep,oddUpdate]

theorem early_clear (chain : Chain n (pairs k) x) (high : 3≤k) (tag : x%1024=453)
    (band : Band n n d 8 8) : Clear n d (12*k+7) := by
  have aux : Scene n k x (2^(5-0)*last x) ⟨4,2,71,122,3,3⟩ :=
    ⟨chain,high,by omega,by norm_num [code,last];omega,
      .inr (by unfold last;omega),by decide +kernel⟩
  have facts := near chain tag (by decide : 0≤5)
  rw [clear_iff,facts.1,facts.2]
  exact aux.denied band

theorem middle_clear (chain : Chain n (pairs k) x) (high : 5≤k)
    (tag : x%1024=453) (band : Band n n d 8 8) : Clear n d (12*k+9) := by
  have aux : Scene n k x (2^(5-2)*last x) ⟨6,2,71,56,3,5⟩ :=
    ⟨chain,high,by omega,by norm_num [code,last];omega,
      .inr (by unfold last;omega),by decide +kernel⟩
  have facts := near chain tag (by decide : 2≤5)
  rw [clear_iff,show 12*k+9=12*k+7+2 by omega,facts.1,facts.2]
  exact aux.denied band

end CollatzMarks.FiveExit
