import CollatzMarks.Neighbor.Floor
import CollatzMarks.Seventh.Extra

/-! Remove the fifth-mark row only after subtracting the
seventh-tick exclusions already booked to it. -/
namespace CollatzMarks.Neighbor
open Finset LocalFloor Across Seventh
open private values from CollatzMarks.Seventh.Rows
variable {n : ℕ}

def columns := (List.range 2187).filter (Route.survivingColumn (Refined.row 2037))

noncomputable def closed := live.filter fun x => x.1=2037
noncomputable def parents := live \ closed
noncomputable def erased := closed ×ˢ range 729
noncomputable def left := Seventh.left \ erased

theorem row : closed = ({2037} : Finset ℕ) ×ˢ columns.toFinset := by
  ext ⟨b,r⟩
  simp only [closed,mem_filter,live,mem_sdiff,LocalFloor.member,mem_product,mem_singleton,
    columns,List.mem_toFinset,List.mem_filter,List.mem_range]
  by_cases e : b=2037
  · subst b
    have ok : 2037 ∈ SievePath.rows := by decide +kernel
    simp [ok,deleted]
  simp [e]

set_option maxRecDepth 8192 in
theorem parent_count : closed.card=268 ∧ parents.card=43802 := by
  have eq : closed.card=268 := by
    rw [row,card_product,card_singleton,one_mul,columns,
      List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    decide +kernel
  rw [parents,card_sdiff_of_subset (show closed⊆live from filter_subset ..),eq,LocalFloor.count]
  decide

theorem old_hits : (erased ∩ Seventh.hits).card=19151 := by
  have sub : erased ⊆ Across.grid :=
    product_subset_product (filter_subset ..) (Subset.refl _)
  have shape : erased ∩ Seventh.hits = erased.filter fun x => cell x=true := by
    ext x
    rw [hits,mem_inter,mem_filter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩
  have sum : (erased ∩ Seventh.hits).card =
      ∑ x ∈ closed, Seventh.height (arm x.1) x.2 := by
    rw [shape,card_filter,erased,sum_product]
    refine sum_congr rfl ?_
    intro x _
    rw [Seventh.size]
    exact sum_congr rfl fun _ _ => by simp [Bool.toNat]
  have sample : rowCost (arm 2037) (Refined.row 2037)=(19151,260) :=
    values (2037,19151,260) (by decide)
  have first := congrArg Prod.fst sample
  rw [rowCost,←List.sum_toFinset _ (List.nodup_range.filter _),Prod.fst_sum] at first
  rw [sum,row,sum_product,sum_singleton]
  exact first

theorem counts :
    erased.card=195372 ∧ (Seventh.left ∩ erased).card=176221 ∧ left.card=30411952 := by
  have total : erased.card=195372 := by
    rw [erased,card_product,parent_count.1,card_range]
  have sub : erased ⊆ Across.grid :=
    product_subset_product (filter_subset ..) (Subset.refl _)
  have eq : Seventh.left ∩ erased = erased \ (erased ∩ Seventh.hits) := by
    ext x
    rw [Seventh.left,mem_inter,mem_sdiff,mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨h.2,fun a => h.1.2 a.2⟩,
      fun h => ⟨⟨sub h.1,fun a => h.2 ⟨h.1,a⟩⟩,h.1⟩⟩
  have fresh : (Seventh.left ∩ erased).card=176221 := by
    rw [eq,card_sdiff_of_subset inter_subset_left,total,old_hits]
  have join := card_sdiff_add_card_inter Seventh.left erased
  rw [fresh,additions.2] at join
  refine ⟨total,fresh,?_⟩
  exact Nat.add_right_cancel (show left.card+176221=30411952+176221 from join)

theorem member (n : ℕ) :
    label n ∈ left ↔ key n∈parents ∧ ¬MovingCut.By n 7 := by
  have sm : suffix n∈range 729 := mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [left,mem_sdiff,survives,parents,mem_sdiff,erased,mem_product]
  change (_ ∧ ¬ (key n∈closed ∧ suffix n∈range 729)) ↔ _
  rw [and_iff_left sm]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

end CollatzMarks.Neighbor
