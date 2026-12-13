import CollatzMarks

/-! The slower single-even example from the previous client. -/
namespace CheckpointClient
open CollatzMarks CollatzMarks.FirstCheckpoint

theorem seed_contact :
    AfterTurn.Clear 181159593492557671 179 42 ∧
    (collatzStep^[180]) 181159593492557671=349341068962836448 ∧
    (collatzStep^[1]) 116447022987612149=349341068962836448 ∧
    116447022987612149%12=5 ∧ Cluster.FirstDrop 181159593492557671 181 :=
  ⟨quiet (dvd_zero _), (through_180 0).1, (through_180 0).2, by decide, first_drop 0⟩

theorem original_five : FiveHit 181159593492557671 180 1 :=
  actual_five (u:=0) rfl

theorem first_letter : AnyHit (lane 2166) 0 41 ∧ MarkedClear (lane 2166) 179 42 ∧
    FiveHit (lane 2166) 180 1 :=
  ⟨direct (.refl _), quiet_five (by decide), actual_five (by decide)⟩

theorem second_letter : FiveHit (lane 14987) 1 42 ∧ MarkedClear (lane 14987) 1 41 := by
  refine ⟨exception (.refl _),marked_clean.mpr ?_⟩
  rw [before_five (.inl (by decide)) (by decide),earlyFive]
  omega

theorem last_bit : AnyHit (lane 9) 180 1 ∧ MarkedClear (lane 9) 180 42 := by
  refine ⟨actual _,marked_clean.mpr ?_⟩
  rw [bit (by decide)]
  decide

#print axioms seed_contact
#print axioms original_five
#print axioms first_letter
#print axioms second_letter
#print axioms last_bit
end CheckpointClient
