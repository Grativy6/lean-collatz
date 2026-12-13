import CollatzMarks.FiveExit.Blocks

/-! Away from five known cycles, multiplying by two costs
at most a factor of two. Taking an odd predecessor costs
at most 49/72. Zero is reserved for the omitted states. -/
namespace CollatzMarks.FiveExit
variable {e j : ℕ}

def Rule (e : ℕ) :=
  weight e ≠ 0 →
    226≤weight e ∧ e≤weight e ∧
    (weight (2*e) ≠ 0 ∧ weight (2*e)≤2*weight e) ∧
    ((2*e+115)%3=0 → weight ((2*e+115)/3) ≠ 0 ∧
      72*weight ((2*e+115)/3)≤49*weight e)

instance : Decidable (Rule e) := by unfold Rule;infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
private theorem finite : ∀ q∈List.range 120, ∀ r∈List.range 256,
    Rule (q*256+r) := by decide +kernel

theorem rule (e : ℕ) : Rule e := by
  by_cases small : e<30720
  · have h := finite (e/256) (List.mem_range.mpr (by omega)) (e%256)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    rwa [show e/256*256+e%256=e by omega] at h
  unfold Rule
  simp only [weight,if_neg (by omega : ¬e<20480),if_neg (by omega : ¬2*e<20480),
    if_neg (by omega : ¬(2*e+115)/3<20480)]
  omega

theorem tiny : ∀ e∈List.range 39, 0<e → 226≤weight e ∧ weight e≤1060 := by decide +kernel

end CollatzMarks.FiveExit
