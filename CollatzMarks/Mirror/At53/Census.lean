import CollatzMarks.Mirror.At53.Unit


/-! At step 33 of this line, count the indices with an eligible
first meeting through 53 odd updates on the companion. -/
namespace CollatzMarks.Mirror.At53
open CollatzMarks CollatzMarks.Mirror CollatzMarks.Mirror.Seventeen Finset

/-- Checkpoints must be 5 modulo 12. Units can have any nonzero residue modulo three. -/
def winners := (range 729).filter fun j => row j=true

theorem class_iff (j : ℕ) :
    AtMost true 17 (source j) 53 ↔ j%729 ∈ winners := by
  rw [←row_iff,periodic j,winners,mem_filter,mem_range]
  exact ⟨fun ok => ⟨Nat.mod_lt _ (by decide),ok⟩,And.right⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem exact_count : winners.card=69 := by decide +kernel

def eligible (j : ℕ) :=
  decide (j%3≠0 ∨ j%243=42 ∨ j%243=123) || extra (partner j)

def units := (range 729).filter fun j => eligible j=true

theorem units_iff (j : ℕ) : UnitBy j 53 ↔ j%729 ∈ units := by
  have three : j%729%3=j%3 := Nat.mod_mod_of_dvd _ (by decide)
  have five : j%729%243=j%243 := Nat.mod_mod_of_dvd _ (by decide)
  rw [extra_iff,covered,←extra_test,periodic_extra,units,mem_filter,mem_range,eligible,
    Bool.or_eq_true,decide_eq_true_eq,three,five]
  exact ⟨fun ok => ⟨Nat.mod_lt _ (by decide),ok⟩,And.right⟩

theorem subset : winners ⊆ units := by
  intro j h
  have lt := mem_range.mp (mem_filter.mp h).1
  rw [←Nat.mod_eq_of_lt lt] at h ⊢
  obtain ⟨_,_,p,k,sm,mark,hit,bill⟩ := (class_iff j).mpr h
  have := mark rfl
  exact (units_iff j).mp ⟨p,k,sm,by omega,hit,bill⟩

theorem no_least {j : ℕ} (h : j%729 ∈ units) : ¬LeastUnitFailure (source j) := by
  obtain ⟨p,t,small,prime,hit,_⟩ := (units_iff j).mpr h
  exact fun fail => fail.no_meeting small prime ⟨_,_,hit.1⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem unit_count : units.card=500 := by decide +kernel

theorem other_count : ((range 729) \ units).card=229 := by
  rw [card_sdiff_of_subset (show units ⊆ range 729 from filter_subset _ _),card_range,unit_count]

end CollatzMarks.Mirror.At53
