import CollatzMarks

/-! A small block, a family of blocks and a fixed origin where
agreement on the two paths does not persist on any binary cylinder. -/
namespace PairMapClient
open CollatzMarks CollatzMarks.PairMap CollatzMarks.Reverse CollatzMarks.SixReturns
open private time_sound from CollatzMarks.Returns.SixReturns

theorem seven (k : ℕ) (small : k<7) : (collatzStep^[22]) (3360+k)=38 ∧
    FirstOne (3360+k) 43 ∧ oddMoves (3360+k) 43=12 := by
  interval_cases k <;> refine ⟨?_,time_sound ?_,?_⟩ <;> decide +kernel

theorem eighth : FirstOne 3367 87 := time_sound (by decide +kernel)

theorem arbitrary (length limit : ℕ) :
    ∃ n t o : ℕ, limit<n ∧ n ≡ 17 [MOD 384] ∧
      ∀ k≤length, FirstOne (n+k) t ∧ oddMoves (n+k) t=o :=
  runs 7 1 17 length limit

theorem fixed_origin : Box (lhs 0) (rhs 0) 734 ∧ ¬Bounded (4*scale) (3*scale) (lhs 0) (rhs 0) :=
  ⟨⟨734,le_rfl,519,by decide,origin.1.trans origin.2.2.1.symm⟩,no_bound⟩

theorem later (h : ℕ) :
    ∃ q>0, 729∣q ∧ Stable q ∧ ¬Box (lhs q) (rhs q) h ∧ ReachesOne (lhs q) := by
  obtain ⟨q,gt,res,ok,no,one⟩ := late (by decide : 0<1) 0 6 h 0
  exact ⟨q,gt,res,ok,no,one.reachesOne_iff.mpr ⟨0,rfl⟩⟩

#print axioms seven
#print axioms eighth
#print axioms arbitrary
#print axioms fixed_origin
#print axioms later
end PairMapClient
