import CollatzMarks.ClockGap.Flow

/-! Compare the exact remaining mass after all seven routes
against the previous 352-bit census. -/
namespace CollatzMarks.ClockGap
open Finset LocalFloor

def benefit (d : ℕ) :=
  ((List.range 27).map (flow (2^(d+23)+1) d)).sum % 2^(d+23)

theorem benefit_count (d : ℕ) : benefit d=(clearCells d).card := by
  have w := bound d
  have small : (clearCells d).card<2^(d+23) :=
    (card_filter_le ..).trans_lt ((card_filter_le ..).trans_lt ((card_range _).trans_lt w))
  have h := SievePath.unpacked (clearCells d) (Thin.odds (11+d)) (B:=2^(d+23)+1) (by omega)
  rw [Nat.add_sub_cancel] at h
  rw [benefit,flow_count (by omega),all_scores,h]

theorem subtract (d : ℕ) : (remainingCells d).card+benefit d=(net d).card := by
  have sub := clean_subset d
  rw [remainingCells,benefit_count,card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]

def earned : ℕ :=
  582060367470346771346420565428472713451688775882636347286230083469852826487550364246720809350092392

def leaves : ℕ :=
  27274673926821767129045649444464669413333424346348177355193842555153904998230716778994823511388284896911

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
theorem credited : benefit 352=earned := by decide +kernel

theorem residual : (remainingCells 352).card=leaves := by
  have h := subtract 352
  rw [credited,after] at h
  exact Nat.add_right_cancel (h.trans (by decide +kernel : net352=leaves+earned))

theorem relative :
    2134*(net 352).card < 100000000*benefit 352 ∧
    100000000*benefit 352 < 2135*(net 352).card := by
  rw [after,credited];decide +kernel

end CollatzMarks.ClockGap
