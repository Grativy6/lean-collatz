import CollatzMarks.Halving.Components

namespace HalvingClient
open CollatzMarks Halving Second PairArrival ExitBudget IntervalMap Reverse

theorem left : Aligned 163263103 2 := by
  refine ⟨⟨⟨1275493,?_,?_,?_⟩,by decide,by decide,?_,?_⟩,le_rfl,by decide,by decide⟩ <;>
    decide +kernel

theorem right : Aligned 203573887 2 := by
  refine ⟨⟨⟨1590421,?_,?_,?_⟩,by decide,by decide,?_,?_⟩,le_rfl,by decide,by decide⟩ <;>
    decide +kernel

theorem compare :
    163263103%(2^11*3^9)=203573887%(2^11*3^9) ∧
    ¬Later 163263103 7 9 ∧ ¬Later 203573887 7 9 ∧
    ¬Extra 163263103 7 2 9 ∧ Extra 203573887 7 2 9 ∧
    (collatzStep^[20]) 203573887=1956516034 ∧
    (collatzStep^[43]) 169453567=1956516034 ∧
    oddMoves 203573887 20=9 ∧ oddMoves 169453567 43=18 := by
  refine ⟨by decide,left.before,right.before,left.switch.not.mpr (by unfold Double;decide +kernel),
      right.switch.mpr (by unfold Double;decide +kernel),
      ?_,?_,?_,?_⟩ <;> decide +kernel

theorem unbounded (B : ℕ) : ¬Reads 90 (2^99*3^90) B ∧ Reads 90 (2^100) B := by
  rw [exact_price (by decide),exact_price (by decide)]
  decide +kernel

theorem converges_anyway (B : ℕ) :
    ∃ n>B, Aligned n 2 ∧ ¬Extra n 7 2 9 ∧ ReachesOne n := by
  obtain ⟨_,_,y,big,_,a,_,_,join,_,miss⟩ :=
    both_answers (by decide : 0<1) (by decide : 2≤2) 9 B
  exact ⟨y,big,a,miss,join.reachesOne_iff.mpr ⟨0,rfl⟩⟩

end HalvingClient
