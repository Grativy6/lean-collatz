import CollatzMarks.LocalFloor.Overlap

/-! Remove the clock intersections exactly once, even though
one marked prefix can have many passing descendants. -/
namespace CollatzMarks.LocalFloor
open Finset Thin
open scoped Classical
variable {n d : ℕ}

def gains (d : ℕ) :=
  ((List.range 27).map (extraRun (2^(d+23)+1) d)).sum % 2^(d+23)

theorem saved (d : ℕ) : gains d=(marked d).card := by
  have w := bound d
  have small : (marked d).card<2^(d+23) :=
    (card_filter_le ..).trans_lt ((card_filter_le ..).trans_lt ((card_range _).trans_lt w))
  have h := SievePath.unpacked (marked d) (odds (11+d)) (B:=2^(d+23)+1) (by omega)
  rw [Nat.add_sub_cancel] at h
  rw [gains,marked_count (by omega),all_scores,h]

noncomputable def net (d : ℕ) := grid d \ marked d

theorem deduct (d : ℕ) : (net d).card+gains d=(grid d).card := by
  have incl : marked d⊆grid d := filter_subset ..
  rw [net,saved,card_sdiff_of_subset incl,Nat.sub_add_cancel (card_le_card incl)]

theorem keep : n∈net d ↔ n∈grid d ∧ ¬tag d n := by
  rw [net,marked,mem_sdiff,mem_filter];tauto

def gain352 : ℕ :=
  61937146636358761355861558500776775727261299937383019664536476396786354763

def net352 : ℕ :=
  27275255987189237475816995865030097886046876035124059991541128785237374851057204329359070232197634989303

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16384 in
theorem gain : gains 352=gain352 := by decide +kernel

theorem after : (net 352).card=net352 := by
  have h := deduct 352
  rw [gain,census] at h
  exact Nat.add_right_cancel (h.trans (by decide +kernel : retained352=net352+gain352))

end CollatzMarks.LocalFloor
