import CollatzMarks.Side.Entries

/-! Read the delayed checkpoint, the step-47 replacement, and the
two different first meetings using only the exported statements. -/
namespace SideClient
open CollatzMarks CollatzMarks.Side

def ticket : ℕ :=
  43542256975392750644598913559027188855974542742611457075999054813

theorem selected_ticket : selected 3 131 ticket := by
  unfold selected
  decide +kernel

theorem budget_137 (h : ℕ) : By ticket 137 h ↔ 31≤h :=
  first le_rfl (by decide) selected_ticket

theorem one_more (h : ℕ) : By ticket 138 h ↔ 31≤h :=
  first le_rfl (by decide) (by unfold selected;decide +kernel : selected 3 132 ticket)

theorem schedule (r B : ℕ) :
    ∃ t>B, selected r 131 t ∧ ReachesOne (home t) ∧
      (∀ p<home t, p%12=5 → ¬Entrance.Seen p (home t) 137 (20+2*r)) ∧
      low r t<home t ∧ low r t%12=5 := by
  obtain ⟨t,big,pick,join⟩ := in_component (by decide : 0<1) r 131 B
  exact ⟨_,big,pick,join.reachesOne_iff.mpr ⟨0,rfl⟩,delayed pick⟩

theorem substitution :
    home (family 0)=370705231383852029 ∧
      guest 11 (family 0)=535021729832850773 ∧
      alternate 0=260358132329948201 ∧
      (collatzStep^[47]) (home (family 0))=1605065189498552320 ∧
      (collatzStep^[62]) (alternate 0)=1605065189498552320 := by decide +kernel

theorem crossing (d : ℕ) : By (family 0) d 47 ↔ 6≤d := by
  exact budget_at_47 (k:=0) (by unfold selected;decide +kernel)

theorem twin_times :
    Carry.Same 137 (home (left 0)) (home (right 6274915682262253965343439322418250)) ∧
    ¬Carry.Same 138 (home (left 0)) (home (right 6274915682262253965343439322418250)) ∧
    By (left 0) 12 3 ∧ ¬By (right 6274915682262253965343439322418250) 12 3 := by
  rw [Carry.same_iff,Carry.same_iff,twelve,other le_rfl]
  decide +kernel

theorem later_rows {t h : ℕ} :
    (selected 12 0 t → (By t 6 h ↔ 51≤h)) ∧
    (selected 13 0 t → (By t 6 h ↔ 57≤h)) ∧
    (selected 14 0 t → (By t 6 h ↔ 59≤h)) ∧
    (selected 15 0 t → (By t 6 h ↔ 57≤h)) ∧
    (selected 16 0 t → (By t 6 h ↔ 63≤h)) ∧
    (selected 17 0 t → (By t 6 h ↔ 61≤h)) :=
  ⟨Table.Row.first Table.checked12, Table.Row.first Table.checked13,
   Table.Row.first Table.checked14, Table.Row.first Table.checked15,
   Table.Row.first Table.checked16, Table.Row.first Table.checked17⟩

#print axioms SideClient.later_rows
#print axioms SideClient.budget_137
#print axioms SideClient.crossing
#print axioms SideClient.twin_times
#print axioms CollatzMarks.Side.exact_modulus
#print axioms CollatzMarks.Side.equivalent

end SideClient
