import CollatzMarks.Fourth.Populations

/-! Changing the deadline can either resolve a partial reading
or introduce a new distinction for the same source. -/
namespace CollatzMarks.Fourth
open MovingCut Across Finset

private theorem join_records (x y : Tree) :
    records (x.join y)=records x ∪ records y := by
  ext q
  simp only [records,mem_filter,Tree.both,Bool.or_eq_true,mem_union]
  exact and_or_left

theorem newly_open : (records unionTree \ records bothTree).card=4011 := by
  have add := join_records unionTree bothTree
  have h := Finset.card_union_add_card_inter (records unionTree) (records bothTree)
  rw [←add,count_records,count_records,count_records,populations.2.1,populations.2.2.1,
    populations.2.2.2] at h
  have h' := Finset.card_sdiff_add_card_inter (records unionTree) (records bothTree)
  rw [count_records,populations.2.2.1] at h'
  omega

theorem newly_closed :
    ((records unionTree ∩ records bothTree) \ records firstTree).card=16847 := by
  have sub : records firstTree ⊆ records unionTree ∩ records bothTree := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨a,by rw [unionTree,Tree.both,b];rfl⟩,
      mem_filter.mpr ⟨a,by rw [bothTree,Tree.both,b];rfl⟩⟩
  have h := Finset.card_sdiff_add_card_inter (records unionTree) (records bothTree)
  rw [newly_open,count_records,populations.2.2.1] at h
  rw [card_sdiff_of_subset sub, count_records firstTree, populations.1]
  omega

end CollatzMarks.Fourth
