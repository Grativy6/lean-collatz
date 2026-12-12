import CollatzMarks.ExitBudget.Digits

/-! The first branch after the exit. One predecessor is already on
the original path. The other can be read at a fixed time on 2w+1,
even when the original rise is arbitrarily long. -/
namespace CollatzMarks.ExitBudget
open Reverse Mirror Mirror.Seventeen
open private twice from CollatzMarks.ExitBudget.Turn
open private carry from CollatzMarks.ExitBudget.Carry

variable {n x k r j u b : ℕ}

private theorem split_odd (odd : x%2=1) (low : n≤x) :
    Reach n (3*x+1) (k+1) ↔ Reach n x k ∨ Reach n (2*(3*x+1)) (k+1) := by
  constructor
  · rintro ⟨p,t,small,unit,hit,ct⟩
    obtain _|t := t
    · rw [Function.iterate_zero_apply] at hit;omega
    rw [Function.iterate_succ_apply',collatzStep] at hit
    rw [oddMoves,oddUpdate] at ct
    split at hit
    · rename_i even
      rw [Nat.even_iff] at even
      exact .inr ⟨p,t,small,unit,by omega,by omega⟩
    rename_i ne
    rw [Nat.even_iff] at ne
    rw [if_neg ne] at ct
    exact .inl ⟨p,t,small,unit,by omega,by omega⟩
  rintro (⟨p,t,small,unit,go,ct⟩|⟨p,t,small,unit,go,ct⟩)
  · refine ⟨p,t+1,small,unit,?_,?_⟩
    · rw [Function.iterate_succ_apply',go,collatzStep,if_neg (by rw [Nat.even_iff];omega)]
    rw [oddMoves,go,oddUpdate,if_neg (by omega)];omega
  refine ⟨p,t+1,small,unit,?_,?_⟩
  · rw [Function.iterate_succ_apply',go];simp [collatzStep]
  rw [oddMoves,go,oddUpdate,if_pos (by omega),add_zero];exact ct

private theorem lifted_turn (start : source j+1=2^r*u) (odd : u%2=1)
    (single : endValue (source j) r%4=2) :
    let x := endValue (source j) r/2
    (collatzStep^[2*r+2]) (source j)=3*x+1 ∧
    oddMoves (source j) (2*r+2)=r+1 ∧
    2*(3*x+1)=endValue (lifted j) (r+1) := by
  obtain ⟨go,ct⟩ := after start odd
  have base : lifted j+1=2^(r+1)*u := by
    rw [lifted,show 2*source j+1+1=2*(source j+1) by ring,start,pow_succ',Nat.mul_assoc]
  have y := end_eq base
  rw [pow_succ',Nat.mul_assoc,←end_eq start] at y
  dsimp only
  rw [show 2*r+2=2*r+1+1 by omega,Function.iterate_succ_apply',oddMoves,go,ct,
    collatzStep,if_neg (by rw [Nat.even_iff];omega),oddUpdate,if_neg (by omega)]
  omega

/-- On the single-even exit, comparing against the lifted orbit retains
the original strict size limit. The auxiliary origin is never substituted
for the number that the partner must beat. -/
theorem single_iff (late : 17≤r) (start : source j+1=2^r*u) (odd : u%2=1)
    (single : endValue (source j) r%4=2) (lo : 36≤b) (hi : b≤37) :
    Touch (source j) (2*r+2) b ↔ j%729∈At53.units ∨ j%729∈alternatives := by
  have floor := twice (by omega) start
  obtain ⟨go,ct⟩ := after start odd
  obtain ⟨atNext,price,eq⟩ := lifted_turn start odd single
  have previous : Reach (source j) (endValue (source j) r/2) (r+b) ↔ j%729∈At53.units := by
    have result := (one_even (by omega) start odd single b).trans (flat late ⟨_,start⟩ lo hi)
    unfold Touch at result
    rwa [go,ct] at result
  unfold Touch
  rw [atNext,price,show r+1+b=r+b+1 by omega,
    split_odd (by omega) (by omega),previous,eq,
    show r+b+1=r+1+b by omega,forward_lift late ⟨_,start⟩ lo hi,anchor_test _ 36 (by decide) (by decide)]

def region := At53.units ∪ alternatives

/-- The two prices agree both here and one ordinary step later. -/
theorem next_iff (late : 17≤r) (start : source j+1=2^r*u) (odd : u%2=1)
    (lo : 36≤b) (hi : b≤37) :
    Touch (source j) (2*r+2) b ↔ j%729∈region ∨ (3^r*u)%4=1 := by
  have eq := end_eq start
  by_cases extra : (3^r*u)%4=1
  · exact iff_of_true (((exit_iff late start odd lo hi).mpr (.inr extra)).advance
      (by omega)) (.inr extra)
  have par : 3^r%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  have even : (3^r*u)%2=1 := by rw [Nat.mul_mod,par,odd]
  rw [single_iff late start odd (by omega) lo hi,region,Finset.mem_union,or_iff_left extra]

theorem next_pair (late : 17≤r) (start : source j+1=2^r*u) (odd : u%2=1)
    (lo : 36≤b) (hi : b≤37) :
    Touch (source j) (2*r+3) b ↔ j%729∈region ∨ (3^r*u)%4=1 := by
  have eq := end_eq start
  by_cases extra : (3^r*u)%4=1
  · exact iff_of_true (((exit_iff late start odd lo hi).mpr (.inr extra)).advance
      (by omega)) (.inr extra)
  have par : 3^r%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  have even : (3^r*u)%2=1 := by rw [Nat.mul_mod,par,odd]
  have single : endValue (source j) r%4=2 := by omega
  obtain ⟨go,ct,_⟩ := lifted_turn start odd single
  have floor := twice (by omega) start
  rw [←next_iff late start odd lo hi]
  let x := endValue (source j) r/2
  have hx : x%2=1 := by unfold x;omega
  have big : source j ≤ (3*x+1)/2 := by unfold x;omega
  have close : Reach (source j) ((3*x+1)/2) (r+1+b) ↔
      Reach (source j) (3*x+1) (r+1+b) := by
    rw [carry (.inr (by omega : ((3*x+1)/2)%3=2)) big,show 2*((3*x+1)/2)=3*x+1 by omega]
  unfold Touch
  rw [show 2*r+3=2*r+2+1 by omega,Function.iterate_succ_apply',oddMoves,go,ct,
    collatzStep,if_pos (by rw [Nat.even_iff];omega),oddUpdate,if_pos (by omega),add_zero]
  exact close

end CollatzMarks.ExitBudget
