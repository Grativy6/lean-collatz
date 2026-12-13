import CollatzMarks.Fifth.Three

/-! The three surviving binary cases. The fifth and sixth
ticks can each change only one of them. -/
namespace CollatzMarks.Fifth
open Across LocalFloor MovingCut Reverse
variable {n : ℕ}

theorem start1 (mark : n%12=5) (arm : n%8=1) :
    By n 5 ↔ By n 4 := by
  obtain ⟨h,_⟩ := Fourth.first_three mark
  have s := (VisitRay.triple (by omega : (collatzStep^[3]) n%2≠0)).1
  change (collatzStep^[4]) n=_ at s
  exact quiet (y:=(collatzStep^[4]) n/2) (i:=4) (by omega) (.inr (by omega)) (.inl (by omega))

private theorem next1 (mark : n%12=5) (arm : n%8=1) :
    By n 6 ↔ By n 5 ∨ (n%16=9 ∧ SixthTest n) := by
  obtain ⟨h,a⟩ := Fourth.first_three mark
  obtain ⟨s,b,_⟩ := VisitRay.triple (by omega : (collatzStep^[3]) n%2≠0)
  change (collatzStep^[4]) n=_ at s
  obtain ⟨v,c,_⟩ := VisitRay.halve (by omega : (collatzStep^[4]) n%2=0)
  change (collatzStep^[5]) n=_ at v
  have line : 8*((collatzStep^[5]) n)=9*n+7 := by omega
  by_cases odd : n%16=9
  · have par : (collatzStep^[5]) n%2=1 := by omega
    obtain ⟨step,fee,_⟩ := VisitRay.triple (by omega : (collatzStep^[5]) n%2≠0)
    have price : oddMoves n 5 = 2 := by rw [c,b,a]
    have cost : oddMoves n 6 = 3 := by rw [fee,price]
    rw [at_end,at_end,cost,price,step,and_iff_right odd]
    rw [odd_fork (by omega) par (by omega) (show 8*(3*((collatzStep^[5]) n)+1)=27*n+29 by omega)]
    rw [three_odd mark (by clear * - odd mark;omega)]
  simp only [odd,false_and,or_false]
  exact quiet (y:=(collatzStep^[5]) n/2) (i:=5) (by omega) (.inl (by omega)) (.inr (by omega))

theorem at13 (mark : n%12=5) (arm : n%16=13) (high : 37≤n) :
    By n 5 ↔ By n 4 ∨ FifthTest n := by
  obtain ⟨h,a⟩ := Fourth.first_three mark
  obtain ⟨s,b,_⟩ := VisitRay.halve (by omega : (collatzStep^[3]) n%2=0)
  change (collatzStep^[4]) n=_ at s
  have par : (collatzStep^[4]) n%2=1 := by omega
  obtain ⟨step,fee,_⟩ := VisitRay.triple (by omega : (collatzStep^[4]) n%2≠0)
  have price : oddMoves n 4 = 1 := by rw [b,a]
  have cost : oddMoves n 5 = 2 := by rw [fee,price]
  rw [at_end,at_end,cost,price,step]
  rw [odd_fork (by omega) par (by omega) (show 8*(3*((collatzStep^[4]) n)+1)=9*n+11 by omega)]
  rw [two_odd mark high]

private theorem next125 (mark : n%12=5) (arm : n%128=125) : By n 6 ↔ By n 5 := by
  obtain ⟨h,_⟩ := Fourth.first_three mark
  have s := (VisitRay.halve (by omega : (collatzStep^[3]) n%2=0)).1
  change (collatzStep^[4]) n=_ at s
  have step := (VisitRay.triple (by omega : (collatzStep^[4]) n%2≠0)).1
  change (collatzStep^[5]) n=_ at step
  exact quiet (y:=(collatzStep^[5]) n/2) (i:=5) (by omega) (.inl (by omega)) (.inl (by omega))

theorem at5 (mark : n%12=5) (arm : n%16=5) :
    By n 5 ↔ By n 4 := by
  obtain ⟨h,_⟩ := Fourth.first_three mark
  have s := (VisitRay.halve (by omega : (collatzStep^[3]) n%2=0)).1
  change (collatzStep^[4]) n=_ at s
  exact quiet (y:=(collatzStep^[4]) n/2) (i:=4) (by omega) (.inl (by omega)) (.inr (by omega))

private theorem next2037 (mark : n%12=5) (arm : n%2048=2037) :
    By n 6 ↔ By n 5 := by
  obtain ⟨h,_⟩ := Fourth.first_three mark
  have s := (VisitRay.halve (by omega : (collatzStep^[3]) n%2=0)).1
  change (collatzStep^[4]) n=_ at s
  have step := (VisitRay.halve (by omega : (collatzStep^[4]) n%2=0)).1
  change (collatzStep^[5]) n=_ at step
  exact quiet (y:=(collatzStep^[5]) n/2) (i:=5) (by omega) (.inl (by omega)) (.inl (by omega))

def Shape (n : ℕ) := n%8=1 ∨ n%128=125 ∨ n%2048=2037

theorem rows (ok : key n ∈ live) : Shape n := by
  have dy := ((LocalFloor.read _).mp ok).1.1.2
  simpa only [Shape,Nat.mod_mod_of_dvd n (by decide : 8 ∣ 2048),
    Nat.mod_mod_of_dvd n (by decide : 128 ∣ 2048),Nat.mod_mod] using dy

theorem sixth (mark : n%12=5) (ok : Shape n) : By n 6 ↔ By n 5 ∨ (n%16=9 ∧ SixthTest n) := by
  rcases ok with a|a|a
  · exact next1 mark a
  · simpa only [show n%16≠9 by omega,false_and,or_false] using next125 mark a
  simpa only [show n%16≠9 by omega,false_and,or_false] using next2037 mark a

end CollatzMarks.Fifth
