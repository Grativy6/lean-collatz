import CollatzMarks.NextCheckpoint.Search
import CollatzMarks.AfterTurn.Rectangle
import CollatzMarks.Alternates.Tight

/-! Two ordinary observations, with the number of odd operations on
the other path capped relative to the original. Neither clock is
silently interpreted as a count of shortcuts. -/
namespace CollatzMarks.Incoming
open Reverse Thin
open private profile_end from CollatzMarks.Window

/-- Keep the comparison bound k fixed while changing the target n. -/
def Before (k n d : ℕ) := ∃ p>0, p<k ∧ ∃ i≤1, ∃ j,
  (collatzStep^[i]) n=(collatzStep^[j]) p ∧ oddMoves p j≤d+i

def Contact (n d : ℕ) := Before n n d

theorem profile_bill (s p : ℕ) :
    oddMoves p (s+odds s p)=odds s p ∧
    (collatzStep^[s+odds s p]) p=(shortcut^[s]) p := by
  constructor
  · induction s generalizing p with
    | zero => rfl
    | succ s ih =>
      have next : odds (s+1) p=odds s (shortcut p)+oddUpdate p := rfl
      have first : oddMoves p (1+oddUpdate p)=oddUpdate p := by
        by_cases even : p%2=0
        · simp [oddMoves,oddUpdate,even]
        have after : collatzStep p=3*p+1 := by rw [collatzStep,if_neg (by rwa [Nat.even_iff])]
        simp [oddMoves,oddUpdate,even,after];omega
      rw [next,show s+1+(odds s (shortcut p)+oddUpdate p)=
          1+oddUpdate p+(s+odds s (shortcut p)) by omega,
        oddMoves_add,first,ordinary_shortcut,ih,Nat.add_comm]
  have hit := ordinary_profile s 0 p
  simpa only [odds,Nat.mul_zero,Nat.zero_add,profile_end] using hit

variable {n p x d s : ℕ}

theorem turn (odd : n%2=1) :
    2*shortcut n=3*n+1 ∧ n<shortcut n ∧ shortcut n%3=2 := by
  rw [shortcut,if_neg (by omega)]
  omega

theorem compress_before {k : ℕ} (odd : n%2=1) (le : k≤n) :
    Before k n d ↔ ∃ p>0, p<k ∧ ∃ s, (shortcut^[s]) p=shortcut n ∧ odds s p≤d+1 := by
  obtain ⟨eq,high,res⟩ := turn odd
  have one : collatzStep n=3*n+1 := by rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  constructor
  · rintro ⟨p,pos,low,i,le,j,hit,paid⟩
    have step : ∃ a, (collatzStep^[a]) p=3*n+1 ∧ oddMoves p a≤d+1 := by
      interval_cases i
      · rw [Function.iterate_zero_apply] at hit
        refine ⟨j+1,by rw [Function.iterate_succ_apply',←hit,one],?_⟩
        rw [oddMoves,←hit,oddUpdate,if_neg (by omega)];omega
      rw [Function.iterate_one,one] at hit
      exact ⟨j,hit.symm,paid⟩
    obtain ⟨a,v,cost⟩ := step
    have endpt : (collatzStep^[a+1]) p=shortcut n := by
      rw [Function.iterate_succ_apply',v,←eq];simp [collatzStep]
    have keep : oddMoves p (a+1)≤d+1 := by
      rw [oddMoves,v,oddUpdate,if_pos (by omega)];omega
    obtain ⟨s,len,go⟩ := AfterTurn.finish (by omega : shortcut n%3≠1) endpt
    change s+odds s p=a+1 at len
    rw [←len,(profile_bill s p).1] at keep
    exact ⟨p,pos,low,s,go,keep⟩
  rintro ⟨p,pos,low,s,hit,cost⟩
  obtain ⟨bill,trace⟩ := profile_bill s p
  rw [hit] at trace
  generalize s+odds s p=j at bill trace
  cases j with
  | zero => rw [Function.iterate_zero_apply] at trace;omega
  | succ j =>
    rw [Function.iterate_succ_apply',collatzStep] at trace
    rw [oddMoves] at bill
    split at trace
    · rename_i even
      rw [Nat.even_iff] at even
      exact ⟨p,pos,low,1,le_rfl,j,by rw [Function.iterate_one,one];omega,by omega⟩
    omega

theorem compressed (odd : n%2=1) :
    Contact n d ↔ ∃ p>0, p<n ∧ ∃ s, (shortcut^[s]) p=shortcut n ∧ odds s p≤d+1 :=
  compress_before odd le_rfl

end CollatzMarks.Incoming
