import CollatzMarks.Mirror.At53.Marked

/-! At unrestricted cost 53 a third extra halving is possible.
Only two new odd entries survive. -/
namespace CollatzMarks.Mirror.At53
open Reverse Seventeen
open private shift from CollatzMarks.Mirror.At53.Entries
open private distinct from CollatzMarks.Mirror.Connect

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
private theorem table115 : Alternates.roots 115 88994310448228316789144 48 =
    [164646205148962488317,164646205148962488316,164646205148962488314,
     164646205148962488312,164646205148962488319,164646205148962488318] := by decide +kernel

theorem more {j x : ℕ} (odd : x%2=1) (go : (collatzStep^[115]) x=target j)
    (bill : oddMoves x 115=48) : x=8*partner j+5 ∨ x=8*partner j+7 := by
  unfold target at go
  obtain ⟨a,mem,eq⟩ := Alternates.lift go bill
  rw [table115] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  unfold partner
  norm_num at eq ⊢
  omega

set_option maxRecDepth 6000 in
theorem lift_more {j x : ℕ} (alt : x=8*partner j+5 ∨ x=8*partner j+7) :
    (collatzStep^[115]) x=target j ∧ oddMoves x 115=48 := by
  rcases alt with rfl|rfl
  · rw [show 8*partner j+5=164646205148962488317+2^(115-48)*(2*(2*j)) by unfold partner;ring]
    exact shift (k:=48) (t:=115) (z:=88994310448228316789144) (x:=164646205148962488317)
      (by decide +kernel) (by decide +kernel) (2*j)
  rw [show 8*partner j+7=164646205148962488319+2^(115-48)*(2*(2*j)) by unfold partner;ring]
  exact shift (k:=48) (t:=115) (z:=88994310448228316789144) (x:=164646205148962488319)
    (by decide +kernel) (by decide +kernel) (2*j)

def Extra (j : ℕ) := ∃ y t, y%3≠0 ∧ t≤125 ∧
    (collatzStep^[t]) y=target j ∧ oddMoves y t=53

theorem extra_iff (j : ℕ) : UnitBy j 53 ↔ UnitBy j 52 ∨ Extra j := by
  have run : 2^17∣source j+1 := ⟨quotient j,by rw [given,pow_zero,mul_one]⟩
  constructor
  · rintro ⟨p,b,small,unit,first,paid⟩
    by_cases low : oddMoves p b≤52
    · exact .inl ⟨p,b,small,unit,first,low⟩
    obtain ⟨_,u,term,hit,count⟩ := enter (h:=16) le_rfl small run first
    change (collatzStep^[u]) p=4*(collatzStep^[34]) (source j) at hit
    rw [target_eq] at hit
    have exactPrice : oddMoves p u=53 := by omega
    refine .inr ⟨p,u,unit,Alternates.early hit exactPrice ?_,hit,exactPrice⟩
    rw [line] at small
    clear * - small
    unfold target
    norm_num at small ⊢
    omega
  rintro (⟨p,b,small,unit,first,paid⟩|⟨p,b,unit,limit,go,ct⟩)
  · exact ⟨p,b,small,unit,first,by omega⟩
  have small : p<source j := by
    have lo := base_lower b p
    rw [ct,go] at lo
    have le := lo.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) limit))
    clear * - le
    rw [line]
    unfold target at le
    norm_num at le ⊢
    omega
  have last : (collatzStep^[b+1]) p=2*(collatzStep^[34]) (source j) := by
    rw [Function.iterate_succ_apply',go,←target_eq,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
    omega
  obtain ⟨odd,_,hit,_⟩ := branch (h:=16) run
  change ((collatzStep^[32]) (source j))%2=1 at odd
  have big : 4<2*(collatzStep^[34]) (source j) := by
    have h := target_eq j
    have l : 8<target j := by unfold target;norm_num;omega
    clear * - h l
    omega
  refine ⟨p,b+1,small,unit,?_,?_⟩
  · apply distinct (i:=32) (j:=b) hit last _ big (.inl (by omega))
    rw [go,←target_eq];omega
  rw [oddMoves,go,oddUpdate,if_pos (by unfold target;omega),ct]

end CollatzMarks.Mirror.At53
