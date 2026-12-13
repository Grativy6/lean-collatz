import CollatzMarks.Neighbor.Final

/-! A client of the adaptive meeting certificate. All clocks are
ordinary Collatz clocks. The quoted bounds count extra odd moves. -/
namespace NeighborClient
open CollatzMarks Neighbor

theorem classified :
    Neighbor.remaining.card=42636 ∧ openCells.card=29600332 ∧
    (Seventh.left.erase Seventh.lone \ openCells).card=987840 :=
  ⟨counts_all.1,counts_all.2,adjusted.2⟩

theorem possible {n k m : ℕ} (leastBad : LeastFailingReturn n)
    (tag : History 3 n [k] m) : (k=2 ∨ k=3) ∧ Across.label n∈openCells :=
  ⟨two_marks leastBad tag,Neighbor.least leastBad⟩

theorem visitors (t : ℕ) :
    let n := 231413+4478976*t
    (∃ p<n, p%12=5 ∧ (8*p+13=n ∨ 2*p=n+5) ∧ Meet n p) ∧
    ∃ i, VisitRay.By n 0 i :=
  ⟨busiest t,Turn.ordinary t⟩

theorem clocks (k : ℕ) :
    let n := 231413+4478976*(61+6561*k)
    ¬VisitRay.By n 14 7 ∧ ∃ i, VisitRay.By n 0 i := trade k

theorem contrast :
    (collatzStep^[20]) 231413=370696 ∧ (collatzStep^[19]) 115709=370696 ∧
    (collatzStep^[28]) 273448949=(collatzStep^[27]) 136724477 ∧
    (collatzStep^[27]) 940643418101=(collatzStep^[24]) 117580427261 := by
  decide +kernel

#print axioms classified
#print axioms possible
#print axioms visitors
#print axioms clocks
#print axioms contrast
#print axioms CollatzMarks.Neighbor.coverage
#print axioms CollatzMarks.Neighbor.Turn.ambiguity

end NeighborClient
