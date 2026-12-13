import CollatzMarks.Seventh.Witness

/-! Follow the target in ordinary time. Three branches end at an
odd input. The remaining cases halve, with one direct entry at 17. -/
namespace CollatzMarks.Seventh
open Reverse MovingCut Fifth
variable {n : ℕ}

private theorem at_odd (par : (collatzStep^[6]) n%2=1) :
    By n 7 ↔ By n 6 ∨ Comes n (oddMoves n 6+12+1) (4*(3*((collatzStep^[6]) n)+1)) := by
  obtain ⟨step,cost,_⟩ := VisitRay.triple (by omega : (collatzStep^[6]) n%2≠0)
  rw [at_end,at_end,step,cost,show oddMoves n 6+1+12=oddMoves n 6+12+1 by omega,
    fresh par]

theorem start1 (mark : n%12=5) (arm : n%8=1) :
    By n 7 ↔ By n 6 ∨ n%128=17 ∨ (n%32=1 ∧ Enter n one) := by
  obtain ⟨h,a⟩ := Fourth.first_three mark
  obtain ⟨s,b,_⟩ := VisitRay.triple (by omega : (collatzStep^[3]) n%2≠0)
  change (collatzStep^[4]) n=_ at s
  obtain ⟨u,c,_⟩ := VisitRay.halve (by omega : (collatzStep^[4]) n%2=0)
  change (collatzStep^[5]) n=_ at u
  by_cases next : n%16=9
  · have v := (VisitRay.triple (by omega : (collatzStep^[5]) n%2≠0)).1
    change (collatzStep^[6]) n=_ at v
    have xy : 8*((collatzStep^[6]) n)=27*n+29 := by clear * - h s u v arm;omega
    clear * - xy next
    have halt := quiet (n:=n) (i:=6) (y:=(collatzStep^[6]) n/2) (by omega)
      (.inr (by omega)) (.inl (by omega))
    simp only [show n%128≠17 by omega,show n%32≠1 by omega,false_and,or_false]
    exact halt
  obtain ⟨v,e,_⟩ := VisitRay.halve (by omega : (collatzStep^[5]) n%2=0)
  change (collatzStep^[6]) n=_ at v
  have line : 16*((collatzStep^[6]) n)=9*n+7 := by omega
  have price : oddMoves n 6=2 := by rw [e,c,b,a]
  clear * - mark arm next line price
  by_cases run : n%32=1
  · have reach : Comes n 15 (4*(3*((collatzStep^[6]) n)+1)) ↔ Enter n one := by
      rw [triple_route (c:=37) (by omega) (by decide)]
      exact ⟨read_triple mark (by simp),write_one mark run⟩
    rw [at_odd (by omega),price,and_iff_right run,or_iff_right (by omega : n%128≠17)]
    exact or_congr Iff.rfl reach
  clear * - next arm run line
  simp only [run,false_and,or_false]
  by_cases early : n%128=17
  · have hit : By n 7 := by
      have step := (VisitRay.halve (by omega : (collatzStep^[6]) n%2=0)).1
      change (collatzStep^[7]) n=_ at step
      exact ⟨(collatzStep^[7]) n,by clear * - step line early;omega,by clear * - step line early;omega,7,le_rfl,0,rfl,Nat.zero_le _⟩
    exact iff_of_true hit (.inr early)
  rw [or_iff_left early]
  exact quiet (i:=6) (y:=(collatzStep^[6]) n/2) (by omega) (.inl (by omega)) (.inl (by omega))

theorem start125 (mark : n%12=5) (arm : n%128=125) :
    By n 7 ↔ By n 6 ∨ Enter n other := by
  obtain ⟨h,a⟩ := Fourth.first_three mark
  obtain ⟨s,b,_⟩ := VisitRay.halve (by omega : (collatzStep^[3]) n%2=0)
  change (collatzStep^[4]) n=_ at s
  obtain ⟨u,c,_⟩ := VisitRay.triple (by omega : (collatzStep^[4]) n%2≠0)
  change (collatzStep^[5]) n=_ at u
  obtain ⟨v,e,_⟩ := VisitRay.halve (by omega : (collatzStep^[5]) n%2=0)
  change (collatzStep^[6]) n=_ at v
  have price : oddMoves n 6=2 := by rw [e,c,b,a]
  have line : 16*((collatzStep^[6]) n)=9*n+11 := by omega
  rw [at_odd (by omega),price]
  apply or_congr Iff.rfl
  change Comes n 15 _ ↔ _
  rw [triple_route (c:=49) (by omega) (by decide)]
  exact ⟨read_triple mark (by simp),write_other mark arm⟩

theorem start2037 (mark : n%12=5) (arm : n%2048=2037) :
    By n 7 ↔ By n 6 ∨ Enter n narrow := by
  obtain ⟨h,a⟩ := Fourth.first_three mark
  obtain ⟨s,b,_⟩ := VisitRay.halve (by omega : (collatzStep^[3]) n%2=0)
  change (collatzStep^[4]) n=_ at s
  obtain ⟨u,c,_⟩ := VisitRay.halve (by omega : (collatzStep^[4]) n%2=0)
  change (collatzStep^[5]) n=_ at u
  obtain ⟨v,e,_⟩ := VisitRay.halve (by omega : (collatzStep^[5]) n%2=0)
  change (collatzStep^[6]) n=_ at v
  have price : oddMoves n 6=1 := by rw [e,c,b,a]
  have line : 32*((collatzStep^[6]) n)=3*n+1 := by omega
  rw [at_odd (by omega),price]
  apply or_congr Iff.rfl
  change Comes n 14 _ ↔ _
  rw [pair_route (n:=n) (by omega)]
  exact ⟨read_pair mark,write_narrow mark arm⟩

end CollatzMarks.Seventh
