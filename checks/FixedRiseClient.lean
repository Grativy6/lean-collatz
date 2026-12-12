import CollatzMarks

/-! Independent positive-path checks on two lifts of the same 52-move result. -/
namespace FixedRiseClient
open CollatzMarks CollatzMarks.Mirror CollatzMarks.Mirror.Seventeen CollatzMarks.Reverse

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem input :
    source 42=3422888269837359251455 ∧ partner 42=3119633780026824982527 ∧
    source 285=23096092307485628039167 ∧
    partner 42%3=0 ∧ partner 285%3=0 ∧
    ((collatzStep^[33]) (source 42))=6744878373681404986916896 ∧
    ((collatzStep^[113]) (partner 42))=6744878373681404986916896 ∧
    ((collatzStep^[123]) 2464895826194034554095)=6744878373681404986916896 ∧
    ((collatzStep^[126]) 3286527768258712738793)=6744878373681404986916896 ∧
    oddMoves (partner 42) 113=48 ∧ oddMoves 2464895826194034554095 123=52 ∧
    oddMoves 3286527768258712738793 126=53 ∧ 3286527768258712738793%12=5 :=
  by decide +kernel

theorem pair :
    UnitRoute 42 2464895826194034554095 123 ∧
    UnitRoute 285 16631995274802970195183 123 ∧
    AtMost true 17 (source 42) 53 ∧ ¬AtMost true 17 (source 285) 53 ∧
    ¬LeastUnitFailure (source 42) ∧ ¬LeastUnitFailure (source 285) :=
  ⟨(unit52 (by decide)).mpr ⟨rfl,0,rfl,by decide +kernel,by decide⟩,
   (unit52 (by decide)).mpr ⟨rfl,3,rfl,by decide +kernel,by decide⟩,
   (checkpoint53 (by decide)).mpr (by decide),
   mt (checkpoint53 (by decide)).mp (by decide),
   additional (by decide), additional (by decide)⟩

theorem boundary : (¬UnitBy 42 51) ∧ (¬UnitBy 285 51) ∧
    ¬AtMost true 17 (source 42) 52 ∧ ¬UnitBy 204 52 := by
  rw [units_by 42 51 (by decide),units_by 285 51 (by decide),
    marked_gap (j:=42) (by decide) 52 (by decide),covered]
  decide

/-- At every index 42+729k the checkpoint is available by 53.
At 285+729k only the unit is available within that odd budget. -/
theorem lifts (k : ℕ) :
    AtMost true 17 (source (42+729*k)) 53 ∧ UnitBy (285+729*k) 53 ∧
    ¬AtMost true 17 (source (285+729*k)) 53 := by
  rw [At53.class_iff,At53.units_iff,At53.class_iff,Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left]
  decide +kernel

theorem counts : At53.winners.card=69 ∧ At53.units.card=500 ∧
    ((Finset.range 729) \ At53.units).card=229 :=
  ⟨At53.exact_count,At53.unit_count,At53.other_count⟩

#print axioms counts
#print axioms lifts
#print axioms At53.class_iff
#print axioms At53.units_iff
#print axioms At53.no_least
#print axioms input
#print axioms pair
#print axioms boundary
#print axioms price_exists
#print axioms Price.only_partner
#print axioms Price.gate
#print axioms Price.reader
#print axioms covered_count
#print axioms checkpoint53
#print axioms partner_target

end FixedRiseClient
