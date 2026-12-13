import CollatzMarks.MovingCut.Rows

/-! Each child has one label even if several visitors succeed. -/
namespace CollatzMarks.MovingCut
open LocalFloor Finset SievePath

theorem before :
    (∑ x ∈ old, fees (useBoth x.1) x.2)=(787761,882249,22104,23341) := by
  have eq : old = (rows.toFinset ×ˢ range 2187).filter
      (fun x => Route.survivingColumn (Refined.row x.1) x.2=true) := by
    ext x
    rw [LocalFloor.member,mem_filter,mem_product,List.mem_toFinset,mem_range]
  have shape (i : ℕ) :
      (∑ j ∈ range 2187, if Route.survivingColumn (Refined.row i) j=true
        then fees (useBoth i) j else 0) = cached i := by
    rw [lookup,rowResult,←sum_filter]
    have nodup : (List.range 2187).Nodup := List.nodup_range
    rw [←List.sum_toFinset _ (nodup.filter _),List.toFinset_filter,List.toFinset_range]
  rw [eq,sum_filter,sum_product,←row_counts,←List.sum_toFinset _ (show rows.Nodup from
    List.nodup_range.filter _)]
  exact sum_congr rfl (fun i _ => shape i)

theorem four : (∑ x ∈ deleted, fees (useBoth x.1) x.2)=(10,10,1,1) := by
  rw [deleted,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  decide +kernel

theorem current : (∑ x ∈ live, fees (useBoth x.1) x.2)=(787751,882239,22103,23340) := by
  have h := sum_sdiff (f:=fun x : Label => fees (useBoth x.1) x.2) included
  rw [four,before] at h
  apply add_right_cancel (b:=((10,10,1,1) : Fees))
  exact h.trans (by decide)

theorem upper {x : Label} (mem : x∈live) : high (useBoth x.1) x.2 ≤ 591 := by
  obtain ⟨⟨row,small⟩,ok⟩ := (LocalFloor.member _).mp (mem_sdiff.mp mem).1
  have rem : TernaryCandidate x.2 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨a,b⟩ := maxima _ (List.mem_range.mpr small) rem
  cases arm : useBoth x.1
  · apply a.resolve_right
    intro bad
    simpa [ok,arm] using bad x.1 row
  apply b.resolve_right
  intro bad
  simpa [ok,arm] using bad x.1 row

theorem hit_count (later : Bool) :
    (hits later).card = ∑ x ∈ live, high (later && useBoth x.1) x.2 := by
  rw [hits,card_filter,Across.grid,sum_product]
  refine sum_congr rfl ?_
  intro x _
  rw [total]
  exact sum_congr rfl (fun i _ => by unfold cell; dsimp; cases signal (later && useBoth x.1) x.2 i <;> rfl)

noncomputable def touched (later : Bool) :=
  live.filter fun x => high (later && useBoth x.1) x.2 > 0

theorem counts :
    (hits false).card=787751 ∧ (hits true).card=882239 ∧
    (touched false).card=22103 ∧ (touched true).card=23340 := by
  have h := current
  simp only [Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,fees] at h
  simp only [hit_count,touched,card_filter,Bool.false_and,Bool.true_and]
  exact h

theorem gains :
    (hits false \ Across.removed).card=1184 ∧
    (hits true \ hits false).card=94488 ∧
    left.card=31244791 := by
  rw [card_sdiff_of_subset ordered.1,card_sdiff_of_subset ordered.2,
    left,card_sdiff_of_subset (show hits true ⊆ Across.grid from filter_subset _ _),
    Across.direct_count,Across.grid_count,counts.1,counts.2.1]
  decide

end CollatzMarks.MovingCut
