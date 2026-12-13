import CollatzMarks.Across.Totals

/-! Read the four populations from the original live grid.
Count each child once even when several visitors succeed. -/
namespace CollatzMarks.Across
open Finset LocalFloor SievePath

theorem before :
    (∑ x ∈ old, stats x.2)=(786577,21660,83,75) := by
  have eq : old = (rows.toFinset ×ˢ range 2187).filter
      (fun x => Route.survivingColumn (Refined.row x.1) x.2=true) := by
    ext x
    rw [LocalFloor.member,mem_filter,mem_product,List.mem_toFinset,mem_range]
  have shape (i : ℕ) :
      (∑ j ∈ range 2187, if Route.survivingColumn (Refined.row i) j=true then stats j else 0)
        = cached (Refined.row i) := by
    rw [lookup,rowTotal,←sum_filter]
    have nodup : (List.range 2187).Nodup := List.nodup_range
    rw [←List.sum_toFinset _ (nodup.filter _), List.toFinset_filter,List.toFinset_range]
  rw [eq,sum_filter,sum_product,←table_total,←List.sum_toFinset _ (show rows.Nodup from
    List.nodup_range.filter _)]
  exact sum_congr rfl (fun i _ => shape i)

theorem four : (∑ x ∈ deleted, stats x.2)=(10,1,0,0) := by
  rw [deleted,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  decide +kernel

theorem current : (∑ x ∈ live, stats x.2)=(786567,21659,83,75) := by
  have h := sum_sdiff (f:=fun x : Label => stats x.2) included
  rw [four,before] at h
  apply add_right_cancel (b:=((10,1,0,0) : Stats))
  exact h.trans (by decide)

theorem max_column {x : Label} (mem : x∈live) :
    height x.2 ≤ 591 ∧ (height x.2=591 ↔ x.2=137) := by
  obtain ⟨⟨row,small⟩,ok⟩ := (LocalFloor.member _).mp (mem_sdiff.mp mem).1
  have rem : TernaryCandidate x.2 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  exact (best _ (List.mem_range.mpr small) rem).resolve_right fun no =>
    Bool.false_ne_true ((no _ row).symm.trans ok)

noncomputable def touched := live.filter fun x => height x.2 > 0
noncomputable def atColumn (t : ℕ) := live.filter fun x => x.2=t

theorem label_count :
    touched.card=21659 ∧ (atColumn 137).card=83 ∧ (atColumn 59).card=75 := by
  have h := current
  simp only [Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,stats] at h
  simp only [touched,atColumn,card_filter]
  exact h.2

noncomputable def grid := live ×ˢ range 729
noncomputable def removed := grid.filter (fun x => wins x.1.2 x.2=true)
noncomputable def remaining := grid \ removed

theorem grid_count : grid.card=32127030 := by
  rw [grid,card_product,LocalFloor.count,card_range]

theorem direct_count : removed.card=786567 := by
  have h := congrArg Prod.fst current
  rw [Prod.fst_sum] at h
  rw [removed,card_filter,grid,sum_product]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro x _
  change _=height x.2
  rw [total]
  exact sum_congr rfl (fun i _ => by cases wins x.2 i <;> rfl)

theorem remaining_count : remaining.card=31340463 := by
  rw [remaining,card_sdiff_of_subset (show removed ⊆ grid from filter_subset _ _),
    grid_count,direct_count]

end CollatzMarks.Across
