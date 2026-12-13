import CollatzMarks.MinusFive.Powers

namespace MinusFiveClient
open CollatzMarks Beyond MinusFive IntervalMap

theorem examples :
    (∀ j, Clear (8^9-5) 0 j ↔ j<45) ∧
    (∀ j, Clear (8^10-5) 0 j ↔ j<52) ∧
    Clear (8^12-5) 0 62 ∧
    (∀ j, Clear (8^21*5-5) 0 j ↔ j<107) ∧
    Clear (8^22*5-5) 0 112 ∧
    Clear (8^27-5) 0 137 :=
  ⟨(exact_time (k:=9) (n:=8^9-5) (u:=1) (d:=0)
    (by decide) (by decide) (by decide) (by decide)).2,
   (exact_time (k:=10) (n:=8^10-5) (u:=1) (d:=0)
    (by decide) (by decide) (by decide) (by decide)).2,
   exact_time (k:=12) (u:=1) (by decide) (by decide) (by decide) (by decide),
   (exact_time (k:=21) (n:=8^21*5-5) (u:=5) (d:=0)
    (by decide) (by decide) (by decide) (by decide)).2,
   survives (k:=22) (u:=5) (by decide) (by decide) (by decide) (by decide),
   through_137⟩

theorem late_first (B : ℕ) :
    ∃ d>B, ∀ j, Clear (3^d) (Nat.log 3 (3^d)) j ↔ j<107 := by
  obtain ⟨d,above,_,_,_,first⟩ := power_sample (k:=21) (r:=5) (by decide) (by decide) (by decide) B
  exact ⟨d,above,first.2⟩

theorem rules_out (u : ℕ) (odd : u%8=5) : ¬Minimum (8^21*u-5) := by
  intro bad
  have src : 8^21*u-5+5=2^(3*21)*u := by
    rw [pow_mul,show 2^3=8 by decide,Nat.sub_add_cancel (by omega)]
  have h := miss_needed bad (k:=21) (by decide) src (by omega)
  simp [MinusFive.time,odd] at h

#print axioms CollatzMarks.MinusFive.exact_time
#print axioms CollatzMarks.MinusFive.survives
#print axioms CollatzMarks.MinusFive.residual
#print axioms MinusFiveClient.rules_out
#print axioms MinusFiveClient.late_first

end MinusFiveClient
