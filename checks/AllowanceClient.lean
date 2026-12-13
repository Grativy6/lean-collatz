import CollatzMarks.Allowance.Precision

/-! Check the quantifiers from a separate import. -/
namespace AllowanceClient
open CollatzMarks

theorem allowance_seven (t h : ℕ) (pick : Side.selected 158 1 t) :
    Side.By t 7 h ↔ 415 ≤ h := Allowance.selected pick h

theorem arbitrary_allowance (k t h : ℕ) (pick : Side.selected 158 k t) :
    Side.By t (6+k) h ↔ 415 ≤ h := Allowance.selected pick h

theorem all_three (L floor : ℕ) :
    ∃ a b c, floor < a ∧ floor < b ∧ floor < c ∧
      Carry.Same L (Side.home a) (Side.home b) ∧ Carry.Same L (Side.home b) (Side.home c) ∧
      (∀ h, Side.By a 6 h ↔ 415 ≤ h) ∧
      (∀ h, Side.By b 6 h ↔ 415 ≤ h) ∧
      (∀ h, Side.By c 6 h ↔ 415 ≤ h) ∧
      (∀ h, Side.By a 11 h ↔ 3 ≤ h) ∧
      (∀ h, Side.By b 11 h ↔ 19 ≤ h) ∧
      (∀ h, Side.By c 11 h ↔ 415 ≤ h) := by
  obtain ⟨a,ha,ra,ya,pa⟩ := Allowance.mix 53 L floor (by decide)
  obtain ⟨b,hb,rb,yb,pb⟩ := Allowance.mix 150 L floor (by decide)
  obtain ⟨c,hc,rc,yc,pc⟩ := Allowance.mix 129 L floor (by decide)
  rw [Carry.same_iff] at pa pb pc
  exact ⟨a,b,c,ha,hb,hc,(Carry.same_iff ..).mpr (pa.trans pb.symm),
    (Carry.same_iff ..).mpr (pb.trans pc.symm), First158.first_at ya,
    First158.first_at yb,First158.first_at yc,Allowance.fast_time ra,
    Allowance.late_time rb,Allowance.class129 yc rc⟩

theorem control (t : ℕ) (row : t%2^238=First158.index) (tag : t%243=137) :
    ¬Side.By t 11 20 ∧ Side.By t 11 415 := by
  rw [Allowance.through_twenty,tag,First158.charge row]
  decide

theorem two_questions (k : ℕ) :
    Allowance.EarlyDecides (3^137*2^249) ∧ ¬Allowance.Decides k (3^137*2^249) ∧
    ¬Allowance.EarlyDecides (2^250) ∧ Allowance.Decides k (2^250) := by
  rw [Allowance.early_modulus,Allowance.exact_modulus,Allowance.early_modulus,Allowance.exact_modulus]
  decide +kernel

#print axioms AllowanceClient.arbitrary_allowance
#print axioms AllowanceClient.all_three
#print axioms AllowanceClient.control
#print axioms AllowanceClient.two_questions
end AllowanceClient
