import CollatzMarks.Fourth.Exit
import CollatzMarks.Fourth.Records
import CollatzMarks.VisitRay.Seventeen

/-! Separate consumer of the census, the floor comparison and the
two-clock example. The final theorem states the remaining obligation. -/
namespace FourthClient
open CollatzMarks Across Fourth LocalFloor MovingCut

theorem counts :
    (hits4 \ hits true).card=648630 ∧ left4.card=30596161 ∧
    touched4.card=33663 ∧ ∀ x ∈ live, Fourth.height (useBoth x.1) x.2 ≤ 607 :=
  ⟨gains4.1,gains4.2,Fourth.counts.2,fun _ ok => Fourth.maximum ok⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem example4 :
    LocalFloor.key 4495481 ∈ live ∧ ¬By 4495481 3 ∧ By 4495481 4 ∧
    (collatzStep^[4]) 4495481=10114834 ∧ (collatzStep^[24]) 2806505=10114834 := by
  refine ⟨(LocalFloor.read _).mpr ?_,?_,?_,by decide +kernel,by decide +kernel⟩
  · unfold Refined.Candidate
    decide +kernel
  · rw [←third_cell (by decide)]
    decide +kernel
  exact ⟨2806505,by decide,by decide,4,le_rfl,24,by decide +kernel,by decide +kernel⟩

theorem family (k : ℕ) : ¬By (4495481+25509168*k) 3 ∧ By (4495481+25509168*k) 4 := by
  have first := VisitRay.fixed610 (by decide : 4495481%12=5) (by decide)
    (by decide : 12≤305) (by decide : 3≤610) k
  have second := VisitRay.fixed610 (by decide : 4495481%12=5) (by decide)
    (by decide : 12≤305) (by decide : 4≤610) k
  rw [VisitRay.target,show VisitRay.stride 4495481 12 3=25509168 by decide +kernel] at first
  rw [VisitRay.target,show VisitRay.stride 4495481 12 4=25509168 by decide +kernel] at second
  exact ⟨first.not.mpr example4.2.1,second.mpr example4.2.2.1⟩

theorem same_receipt : (collatzStep^[5]) 5=(collatzStep^[20]) 5 ∧
    165905 < 196613 ∧ VisitRay.By 165905 3 12 :=
  ⟨by decide +kernel, by decide, VisitRay.stays 1⟩

theorem outstanding : CollatzTarget ↔ ∀ a < 4478976, key a ∈ live →
    ∀ t, ∃ d, ¬remains4 a d t := coverage4

#print axioms FourthClient.counts
#print axioms FourthClient.example4
#print axioms FourthClient.family
#print axioms FourthClient.same_receipt
#print axioms FourthClient.outstanding
#print axioms CollatzMarks.VisitRay.cover
#print axioms CollatzMarks.Fourth.newly_open
#print axioms CollatzMarks.Fourth.newly_closed
end FourthClient
