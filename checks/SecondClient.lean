import CollatzMarks.Second.Together

namespace SecondClient
open CollatzMarks Second IntervalMap Entrance

theorem pair :
    ¬Has 4385592295 3 12 ∧ Later 4385592295 3 12 ∧ ¬Later 4402598407 3 12 ∧
    (collatzStep^[10]) 4385592295=33303091498 ∧
    (collatzStep^[41]) 4326563839=33303091498 ∧
    Reverse.oddMoves 4385592295 10=5 ∧ Reverse.oddMoves 4326563839 41=17 := by
  have bigger := turn_three (by decide : 4385592295%64=39)
  have gain := (exactly_new bigger.turn bigger.first (by decide)).mpr
    (by decide +kernel : Added 4385592295)
  have prior := (switch_three (by decide : 6^12≤4402598407) (by decide) (by decide)).not.mpr
    (by decide : 4402598407%64≠39)
  exact ⟨gain.2,gain.1,prior,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem seven :
    ¬Later 7 3 12 ∧ ∃ p>0, p<7 ∧ (collatzStep^[10]) 7=(collatzStep^[2]) p := by
  have t := (Entrance.seven 12).1
  have no : ¬Later 7 3 12 := by
    intro h
    have paid := (complete_window t (by decide) le_rfl (by decide)).mp h
    have room := (paid.resolve_left (Entrance.seven 12).2.1).1
    exact (by decide +kernel : ¬4∣PairArrival.halfway 7 3+1) room
  exact ⟨no,next_halving t (by decide) (s:=1) le_rfl (by decide +kernel) le_rfl (by decide +kernel)⟩

theorem blocked (cost : ℕ → ℕ → ℕ) (B : ℕ) :
    ∃ n>B, Runs n 2 5 ∧ ReachesOne n ∧ ¬Later n 2 (cost 2 5) := by
  obtain ⟨n,big,h,_,meets,miss⟩ :=
    unresolved (by decide : 0<1) le_rfl (by decide : 2≤5) (cost 2 5) B
  exact ⟨n,big,h,meets.reachesOne_iff.mpr ⟨0,rfl⟩,miss⟩

theorem receipt (B : ℕ) (high : 6^12≤B) :
    ReadsLater 34012224 B ∧ ¬ReadsLater 4251528 B := by
  rw [modulus _ _ high,modulus _ _ high];decide

#print axioms pair
#print axioms seven
#print axioms blocked
#print axioms receipt
#print axioms Second.both
#print axioms Second.reader
#print axioms Second.remaining
#print axioms Second.Line.paid237
#print axioms Second.Line.logarithmic
#print axioms Second.Line.less_than_one_in_forty_thousand
#print axioms Second.Line.test_iff
end SecondClient
