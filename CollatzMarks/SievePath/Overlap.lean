import CollatzMarks.SievePath.Slice
import CollatzMarks.SievePath.Total
import CollatzMarks.Climbs.Examples

/-! Intersect the clock proof with the simultaneous prefix screen.
Both examples stay in the old 236201 address. The first costs
no new cells at this horizon. The second really removes cells. -/
namespace CollatzMarks.SievePath
open Thin Climbs.Home Finset

def key : ℕ := 3130427236
def saved : ℕ :=
  57355963397175228242439919355841807595220581237501587678210844933203842790087455398899530

theorem at_seven (t : ℕ) : test 7 12 t ↔ t%2^33=key :=
  same (k:=7) (H:=12) (r:=key) (by unfold test key;decide +kernel)

theorem return_at_seven {t : ℕ} (low : t%2^33=key) :
    Refined.Candidate (start 236201 t) ∧
    ∃ m<start 236201 t, m%12=5 ∧ Meet (start 236201 t) m :=
  old_address (by decide : 4≤7) ((at_seven t).mpr low)

theorem no_extra : slice 236201 24 1339236 352=∅ := by
  apply early_empty _ (by decide)
  intro yes
  have bad : score 236201 23 1339236<bar 23 := by decide +kernel
  exact bad.not_ge (yes 23 (by decide))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
theorem additional : (slice 236201 33 key 352).card=saved := by
  have live : alive 236201 33 key := by decide +kernel
  have final : score 236201 33 key=26 := by decide +kernel
  have calcCount : (slice 236201 33 key 352).card =
      packed (2^(352+1)+1) 33 ((2^(352+1)+1)^26) 319 % 2^(352+1) := by
    have h := slice_count (by decide : key<2^33) 236201 319
    rw [if_pos live,final,show 33+319=352 by decide] at h
    exact h
  rw [calcCount]
  decide +kernel

/-- The new rule excludes just the entire key branch on this
one address. The other addresses use the ordinary prefix test. -/
def rest (d : ℕ) := (survivors 236201 d).filter fun t => ¬t%2^33=key

theorem size_rest (d : ℕ) :
    (slice 236201 33 key d).card+(rest d).card=(survivors 236201 d).card :=
  card_filter_add_card_filter_not (fun t => t%2^33=key)

theorem rest_out {t d : ℕ} (deep : 33≤d) (out : t%2^d∉rest d) :
    Resolved (start 236201 t) := by
  by_cases old : t%2^d∈survivors 236201 d
  · have pick : t%2^33=key := by
      by_contra no
      exact out (mem_filter.mpr ⟨old,by rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 deep)]⟩)
    exact .inr (return_at_seven pick).2
  exact SievePath.out (by unfold start;omega) old

theorem an_address (d : ℕ) : (survivors 236201 d).card≤cells d := by
  rw [row_size]
  have mem : 681∈rows := by
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide),by decide +kernel⟩
  have col : 1≤weight 681 := by decide +kernel
  rw [lookup] at col
  let f := fun i => Route.columnCount (Refined.row i)*(survivors i d).card
  have bound : f 681≤(rows.map f).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem mem)
  exact (Nat.le_mul_of_pos_left _ col).trans bound

def improved (d : ℕ) :=
  cells d - (survivors 236201 d).card + (rest d).card

theorem corrected (d : ℕ) :
    improved d + (slice 236201 33 key d).card = cells d := by
  have eq := size_rest d
  have le := an_address d
  unfold improved
  omega

private theorem close (d : ℕ) (a : (slice 236201 33 key d).card=saved)
    (b : cells d=total352) : improved d + saved = total352 ∧ improved d < cells d := by
  have eq := corrected d
  have positive : 0<saved := by decide
  omega

theorem strict :
    improved 352 + saved = total352 ∧ improved 352 < cells 352 :=
  close 352 additional census

end CollatzMarks.SievePath
