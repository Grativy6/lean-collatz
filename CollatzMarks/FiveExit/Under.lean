import CollatzMarks.FiveExit.Rule

/-! The reference can fall below the incoming point. A linear
bound works on this side too, with fifty small corrections.
All that is used of them is the transition law proved here. -/
namespace CollatzMarks.FiveExit

private def small (b : ℕ) : ℕ :=
  match b with
  | 1 => 245
  | 8 | 14 | 17 | 23 | 26 | 35 | 41 | 44 | 50 => 333
  | 5 | 10 | 37 | 59 => 360
  | 16 => 389
  | 2 | 11 | 29 | 38 | 56 | 83 | 92 | 110 | 119 => 490
  | 65 | 113 | 146 => 529
  | 145 => 572
  | 20 | 74 | 101 | 182 | 236 => 720
  | 32 | 64 | 155 | 227 => 778
  | 259 => 840
  | 275 => 841
  | 47 | 209 => 1058
  | 307 => 1143
  | 290 | 398 => 1144
  | 446 => 1235
  | 470 => 1236
  | 128 | 371 => 1555
  | 518 => 1680
  | 614 => 2285
  | _ => 2*(b+115)

def lowerCost (b : ℕ) := if b<615 then small b else 2*(b+115)

def LowerRule (b : ℕ) : Prop :=
  226≤lowerCost b ∧ lowerCost (2*b)≤2*lowerCost b ∧
  ((2*b+2)%3=0 →
    if 115≤2*b then 72*lowerCost ((2*b-115)/3)≤49*lowerCost b
    else weight ((115-2*b)/3)≠0 ∧ 72*weight ((115-2*b)/3)≤49*lowerCost b)

instance (b : ℕ) : Decidable (LowerRule b) := by unfold LowerRule;infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem lowerRule (b : ℕ) : LowerRule b := by
  by_cases h : b<980
  · have smallCases : ∀ b∈List.range 980, LowerRule b := by decide +kernel
    exact smallCases b (List.mem_range.mpr h)
  unfold LowerRule
  rw [if_pos (by omega : 115≤2*b)]
  simp only [lowerCost,if_neg (by omega : ¬b<615),if_neg (by omega : ¬2*b<615),
    if_neg (by omega : ¬ (2*b-115)/3<615)]
  omega

end CollatzMarks.FiveExit
