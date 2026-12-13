import CollatzMarks.Seventh.Extra

/-! A separate reader of the seventh-tick certificate. -/
namespace SeventhClient
open CollatzMarks LocalFloor Across Seventh

theorem counts :
    (Fifth.left6 \ Seventh.left).card=7797 ∧ Seventh.left.card=30588173 ∧
    (Seventh.left.erase lone).card=30588172 :=
  ⟨additions.1,additions.2,refined.1⟩

theorem fewest :
    (missesAt (key 231413)).card=14 ∧
    ∀ x∈live, 14 ≤ (missesAt x).card := by
  refine ⟨peak.2,fun x h => ?_⟩
  rw [miss_count]
  have := Seventh.maximum h
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem visits :
    ¬MovingCut.By 4541441 6 ∧ MovingCut.By 4541441 7 ∧
    ¬MovingCut.By 4876277 6 ∧ MovingCut.By 4876277 7 ∧
    (collatzStep^[7]) 4541441=(collatzStep^[38]) 4480313 ∧
    (collatzStep^[7]) 4876277=(collatzStep^[25]) 4566353 := by
  have a : key 4541441∈live := (LocalFloor.read _).mpr
    (by unfold Refined.Candidate;decide +kernel)
  have b : key 4876277∈live := (LocalFloor.read _).mpr
    (by unfold Refined.Candidate;decide +kernel)
  refine ⟨?_,(correct a).mp (by decide +kernel),?_,(correct b).mp (by decide +kernel),
    by decide +kernel,by decide +kernel⟩
  · change ¬VisitRay.By 4541441 12 6
    rw [←probe_iff];decide +kernel
  change ¬VisitRay.By 4876277 12 6
  rw [←probe_iff];decide +kernel

theorem price (k d : ℕ) :
    VisitRay.By (1617141749 + 3265173504*k) d 7 ↔
      (if k%3=2 then 14 else 13) ≤ d := Seventh.outlier k d

theorem restriction {t : ℕ} (bad : LeastFailingReturn (Thin.start 231413 t)) :
    t%27=7 := narrow_index bad

theorem outstanding : CollatzTarget ↔ ∀ a < 4478976, key a∈live →
    ∀ t, ∃ d, ¬Seventh.remains a d t := Seventh.coverage

#print axioms SeventhClient.counts
#print axioms SeventhClient.fewest
#print axioms SeventhClient.visits
#print axioms SeventhClient.price
#print axioms SeventhClient.restriction
#print axioms SeventhClient.outstanding
#print axioms CollatzMarks.Seventh.distribution
#print axioms CollatzMarks.Seventh.remaining_indices
end SeventhClient
