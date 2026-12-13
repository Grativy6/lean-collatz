import CollatzMarks.VisitRay.Exception

/-! Two reasons why a partial reading leaves the sixth tick open. -/
namespace SixTicks
open CollatzMarks VisitRay

theorem first_target :
    5%384 = 389%384 ∧ ¬By 5 0 6 ∧ By 389 0 6 ∧
    (collatzStep^[6]) 389 = 220 ∧ (collatzStep^[3]) 293 = 220 := by
  exact ⟨by decide,first 0 6,support (k:=2) (by decide) le_rfl 0,by decide,by decide⟩

theorem high_digit :
    53%64 = 245%64 ∧ By 53 0 6 ∧ ¬By 245 0 6 := by
  exact ⟨by decide,(six_iff (by decide) (by decide)).mpr (by decide +kernel),
    (six_iff (by decide) (by decide)).not.mpr (by decide +kernel)⟩

theorem modulus_test (m : ℕ) :
    (Reads 5 0 6 m ↔ 128 ∣ m) ∧ (0<m → ¬Reads 0 0 6 m) :=
  ⟨sharp,no_modulus le_rfl 0⟩

#print axioms SixTicks.first_target
#print axioms SixTicks.high_digit
#print axioms SixTicks.modulus_test
end SixTicks
