import CollatzMarks.Neighbor.Turn
import CollatzMarks.Seventh.Extra

/-! Compare against the last, nonuniform seven-step certificate.
It already excluded one refinement beyond the uniform price. -/
namespace CollatzMarks.Neighbor
open Finset

theorem overlap : Seventh.lone ∈ clipped := by
  rw [clipped,mem_product,taken,mem_filter]
  exact ⟨⟨Seventh.peak.1,Or.inl (by decide)⟩,mem_range.mpr (by decide)⟩

theorem adjusted :
    openCells ⊆ Seventh.left.erase Seventh.lone ∧
      (Seventh.left.erase Seventh.lone \ openCells).card=987840 := by
  have sub : openCells ⊆ Seventh.left.erase Seventh.lone := by
    intro x hx
    obtain ⟨mem,no⟩ := mem_sdiff.mp hx
    exact mem_erase.mpr ⟨fun h => no (h.symm ▸ overlap),mem⟩
  exact ⟨sub,by rw [card_sdiff_of_subset sub,Seventh.refined.1,counts_all.2]⟩

/-- A whole progression misses with fourteen extra odd moves through
tick seven but succeeds with none if the target clock can vary. -/
theorem trade (k : ℕ) :
    let n := Thin.start 231413 (Turn.index 61 k)
    ¬VisitRay.By n 14 7 ∧ ∃ i, VisitRay.By n 0 i := by
  refine ⟨?_,Turn.ordinary _⟩
  rw [Seventh.at14,show Turn.index 61 k%729=61 by unfold Turn.index;omega]
  exact ⟨by decide,by simp [Seventh.firstPrice]⟩

end CollatzMarks.Neighbor
