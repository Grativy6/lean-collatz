import CollatzMarks.Spare.Bounds

/-! Exactly eight side shapes at surplus through ten for
first climbs of length at least four. -/
namespace CollatzMarks.Spare
open Mirror
variable {r i b c a w d : ℕ}

instance : Decidable (Shadow r c w a) := by unfold Shadow;infer_instance
instance : Decidable (Shape r i b c a w) := by unfold Shape;infer_instance

def Listed (r i b c a w : ℕ) : Prop :=
  (r=4 ∧ i=1 ∧ b=2 ∧ c=2 ∧ a=11 ∧ w=7) ∨
  (r=5 ∧ i=1 ∧ b=2 ∧ c=2 ∧ a=11 ∧ w=5) ∨
  (r=4 ∧ i=1 ∧ b=2 ∧ c=3 ∧ a=11 ∧ w=13) ∨
  (r=4 ∧ i=2 ∧ b=3 ∧ c=2 ∧ a=15 ∧ w=7) ∨
  (r=5 ∧ i=1 ∧ b=2 ∧ c=3 ∧ a=11 ∧ w=9) ∨
  (r=5 ∧ i=2 ∧ b=3 ∧ c=2 ∧ a=15 ∧ w=5) ∨
  (r=6 ∧ i=1 ∧ b=2 ∧ c=3 ∧ a=11 ∧ w=7) ∨
  (r=7 ∧ i=1 ∧ b=2 ∧ c=3 ∧ a=11 ∧ w=5)

instance : Decidable (Listed r i b c a w) := by unfold Listed;infer_instance

theorem width (h : Pays d b c) (cap : d≤10) : b+c≤5 := by
  have price := h.raise cap
  by_contra! bad
  have heavy := Nat.pow_le_pow_right (by decide : 0<2) (show 6≤b+c by omega)
  exact (by decide : ¬2^10*2^6<3^10) (lt_of_le_of_lt (Nat.mul_le_mul_left _ heavy) price)

private def accept (i b a : ℕ) :=
  (List.range (6-b)).all fun c =>
    (List.range 16).all fun u =>
      (List.range (2^(b+c))).all fun w =>
        !decide (Shape (u+4) i b c a w) || decide (Listed (u+4) i b c a w)

private def scan (i : ℕ) :=
  (List.range 6).all fun b =>
    (List.range (4*2^b+1)).all fun a =>
      !decide (Seed i (i+b) a) || accept i b a

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
private theorem certificate : scan 1=true ∧ scan 2=true ∧ scan 3=true ∧ scan 4=true := by
  decide +kernel

theorem Shape.listed (h : Shape r i b c a w) (high : 4≤r) (live : 0 < i)
    (pay : Pays d b c) (cap : d≤10) : Listed r i b c a w := by
  have hi := h.short live pay (by omega)
  have small := width pay cap
  have first := h.first high pay
  have limit := (h.size high).1
  have bound := seed_bound h.1
  have verdict : scan i=true := by
    interval_cases i
    · exact certificate.1
    · exact certificate.2.1
    · exact certificate.2.2.1
    · exact certificate.2.2.2
  have entry := List.all_eq_true.mp verdict b (List.mem_range.mpr (by omega))
  have row := List.all_eq_true.mp entry a (List.mem_range.mpr (by omega))
  simp only [decide_eq_true h.1,Bool.not_true,Bool.false_or] at row
  have last := List.all_eq_true.mp row c (List.mem_range.mpr (by omega))
  have pre := List.all_eq_true.mp last (r-4) (List.mem_range.mpr (by omega))
  have check := List.all_eq_true.mp pre w (List.mem_range.mpr limit)
  simpa only [Nat.sub_add_cancel high,decide_eq_true h,Bool.not_true,Bool.false_or,
    decide_eq_true_eq] using check

theorem Listed.complete (ok : Listed r i b c a w) : Shape r i b c a w := by
  rcases ok with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
    decide +kernel

end CollatzMarks.Spare
