import CollatzMarks.FiveExit.Sharp

/-! At nine repeats the other branch is earlier. From ten
onward the direction reverses. Up to eight repeats the extra
bit cannot change the first meeting time at all. -/
namespace CollatzMarks.FiveExit
open Beyond Entrance Reverse
variable {n k x d : ℕ}

theorem waiting (chain : Chain n (pairs k) x) (high : 9≤k)
    (tag : x%1024=453) (band : Band n n d 8 8) :
    Clear n d (12*k+11) := by
  have g : Scene n k x (2^(5-4)*last x) ⟨8,2,71,465,8,9⟩ :=
    ⟨chain,high,by omega,by norm_num [code,last];omega,
      .inr (by unfold last;omega),by decide +kernel⟩
  obtain ⟨go,fee⟩ := near chain tag (by decide : 4≤5)
  rw [clear_iff,show 12*k+11=12*k+7+4 by omega,go,fee]
  exact g.denied band

theorem nine (chain : Chain n (pairs 9) x) (tag : x%2048=453)
    (band : Band n n d 8 8) (j : ℕ) : Clear n d j ↔ j<120 := by
  have low : x%1024=453 := by omega
  have prior := waiting chain le_rfl low band
  obtain ⟨go,fee⟩ := near chain low (by decide : 5≤5)
  have bound := at_nine chain low
  have rem : last x%6=4 := by unfold last;omega
  have lower : 4≤last x := by unfold last;omega
  let p := last x/3
  have step : collatzStep p=last x := by
    rw [collatzStep,if_neg (by unfold p;rw [Nat.even_iff];omega)]
    unfold p;omega
  have missed : ¬Clear n d (12*9+7+5) := by
    rw [clear_iff,go,fee,not_not,show 2^(5-5)=1 by decide,one_mul]
    exact ⟨p,by unfold p;omega,by unfold p;omega,1,step,
      (Mirror.moves_le ..).trans (by unfold A;omega)⟩
  constructor
  · intro no;by_contra! far;exact missed (no.earlier far)
  intro le;exact prior.earlier (by omega)

theorem ten (chain : Chain n (pairs k) x) (high : 10≤k) (tag : x%2048=453)
    (band : Band n n d 8 8) : Clear n d (12*k+13) := by
  have low : x%1024=453 := by omega
  have g : Scene n k x (last x/2) ⟨10,2,71,156,4,10⟩ :=
    ⟨chain,high,by omega,by norm_num [code,last];omega,
      .inr (by unfold last;omega),by decide +kernel⟩
  obtain ⟨go,fee⟩ := near chain low (by decide : 5≤5)
  rw [show 2^(5-5)=1 by decide,one_mul] at go
  have even : last x%2=0 := by unfold last;omega
  rw [clear_iff,show 12*k+13=12*k+7+5+1 by omega,Function.iterate_succ_apply',
    oddMoves,go,fee,oddUpdate,if_pos even,add_zero,collatzStep,if_pos (Nat.even_iff.mpr even)]
  exact g.denied band

theorem reverse (chain : Chain n (pairs k) x) (high : 9≤k) (tag : x%1024=453)
    (band : Band n n d 8 8) :
    (¬Clear n d (if k=9 then 120 else deadline k) ↔ if k=9 then x%2048=453 else x%2048=1477) := by
  have split : x%2048=453 ∨ x%2048=1477 := by omega
  by_cases eq : k=9
  · subst k
    rw [if_pos rfl,if_pos rfl]
    rcases split with a|b
    · exact iff_of_true ((nine chain a band _).not.mpr (by decide)) a
    exact iff_of_false (not_not.mpr ((sharp chain (by decide) b band _).mpr (by decide)))
      (by omega)
  rw [if_neg eq,if_neg eq]
  rcases split with a|b
  · have same : deadline k=12*k+13 := by unfold deadline;split_ifs <;> omega
    rw [same]
    exact iff_of_false (not_not.mpr (ten chain (by omega) a band)) (by omega)
  exact iff_of_true ((sharp chain (by omega) b band _).not.mpr (lt_irrefl _)) b

end CollatzMarks.FiveExit
