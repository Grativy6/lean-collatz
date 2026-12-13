import CollatzMarks.Neighbor.Ledger

/-! Count the union once. Two entries in the old table were
already excluded before the 44,070-parent calculation. -/
namespace CollatzMarks.Neighbor
open Finset LocalFloor SievePath Seventh

theorem net : (∑ x ∈ live, charge x.1 x.2)=(1434,987841) := by
  have all : (∑ x ∈ old, charge x.1 x.2)=(1436,989161) := by
    have eq : old = (rows.toFinset ×ˢ range 2187).filter
        (fun x => Route.survivingColumn (Refined.row x.1) x.2=true) := by
      ext x
      rw [LocalFloor.member,mem_filter,mem_product,List.mem_toFinset,mem_range]
    have shape (i : ℕ) :
        (∑ j ∈ range 2187, if Route.survivingColumn (Refined.row i) j=true
          then charge i j else 0) = summary i := by
      rw [cached,bill,←sum_filter]
      rw [←List.sum_toFinset _ (List.nodup_range.filter _),List.toFinset_filter,List.toFinset_range]
    rw [eq,sum_filter,sum_product,←raw,←List.sum_toFinset _ (show rows.Nodup from
      List.nodup_range.filter _)]
    exact sum_congr rfl (fun i _ => shape i)
  have gone : (∑ x ∈ deleted, charge x.1 x.2)=(2,1320) := by
    rw [deleted,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
    decide +kernel
  have h := sum_sdiff (f:=fun x : Label => charge x.1 x.2) included
  rw [gone,all] at h
  apply add_right_cancel (b:=((2,1320) : Totals))
  exact h.trans (by decide)

noncomputable def taken := live.filter picked
noncomputable def remaining := live \ taken
noncomputable def clipped := taken ×ˢ range 729
noncomputable def openCells := Seventh.left \ clipped

theorem billed : taken.card=1434 ∧ (∑ x ∈ taken, (missesAt x).card)=987841 := by
  have eq := net
  simp only [Prod.ext_iff,Prod.fst_sum,Prod.snd_sum] at eq
  rw [taken,card_filter,sum_filter]
  constructor
  · refine Eq.trans (sum_congr rfl ?_) eq.1
    intro x _
    dsimp [charge]
    split <;> rfl
  refine Eq.trans (sum_congr rfl ?_) eq.2
  intro x _
  rw [miss_count]
  dsimp [charge]
  split <;> rfl

theorem removed_count : (Seventh.left ∩ clipped).card=987841 := by
  have sub : clipped ⊆ Across.grid :=
    product_subset_product (filter_subset ..) (Subset.refl _)
  have eq : Seventh.left ∩ clipped = clipped.filter fun x => cell x=false := by
    ext x
    rw [Seventh.left,mem_inter,mem_sdiff,hits,mem_filter,mem_filter]
    constructor
    · rintro ⟨⟨_,no⟩,h⟩
      exact ⟨h,by simpa using (show ¬cell x=true from fun y => no ⟨sub h,y⟩)⟩
    rintro ⟨h,no⟩
    exact ⟨⟨sub h,fun y => Bool.false_ne_true (no.symm.trans y.2)⟩,h⟩
  rw [eq,card_filter,clipped,sum_product,←billed.2]
  refine sum_congr rfl ?_
  intro i _
  have r : missesAt i=(range 729).filter fun j => cell (i,j)=false := by
    ext x
    rw [missesAt,mem_sdiff,hitsAt,mem_filter,mem_filter]
    by_cases h : x∈range 729 <;> simp [h]
  rw [r,card_filter]

theorem counts_all :
    remaining.card=42636 ∧ openCells.card=29600332 := by
  have h := card_sdiff_add_card_inter Seventh.left clipped
  rw [removed_count,Seventh.additions.2] at h
  constructor
  · rw [remaining,card_sdiff_of_subset (show taken ⊆ live from filter_subset ..),
      LocalFloor.count,billed.1]
  exact Nat.add_right_cancel (show openCells.card+987841=29600332+987841 from h)

end CollatzMarks.Neighbor
