import CollatzMarks.Full158.Exact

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

theorem control_exact (t : ℕ) (row : t%2^238=First158.index) (tag : t%243=137) (h : ℕ) :
    Side.By t 11 h ↔ 415 ≤ h := Full158.at_137 row tag h

theorem complete_deadline (t d h : ℕ) (row : t%2^237=First158.index%2^237)
    (price : d ≤ 11) (time : h ≤ 415) :
    Side.By t d h ↔ (d=11 ∧ ((t%243=53 ∧ 3 ≤ h) ∨ (t%243=150 ∧ 19 ≤ h))) ∨
      (h=415 ∧ 6 ≤ d ∧ t%2^238=First158.index) :=
  Full158.complete row price time

theorem selected_floor {r k t : ℕ} (pick : Side.selected r k t) (long : 156 ≤ r) (cap : k ≤ 5) :
    ¬Side.By t (6+k) (20+2*r+78) := by
  have seg := ClockGap.restrict pick (by unfold Side.width; omega : 78 ≤ Side.width r)
  change ¬Side.By t (6+k) (ClockGap.whenAt r 78)
  rw [Full158.fall_answers seg long (by omega : 6+k ≤ 11) le_rfl]
  rintro ⟨cost,early⟩
  have five : k=5 := by omega
  have tag := pick.2
  rw [five] at tag
  change 243 ∣ 32*t+3 at tag
  rcases early with h|h <;> omega

theorem sharp (m : ℕ) :
    Full158.Determines m 11 415 ↔ 2^250*3^12 ∣ m := Full158.exact_modulus m

theorem direct (t : ℕ) : Side.By t 12 0 ↔ t%729=706 := by
  rw [Full158.direct_iff le_rfl]; simp

theorem exact_cut (t : ℕ) (tag : t%729=706) : ¬LeastFailingReturn (Side.home t) :=
  Full158.excludes_706 tag

theorem excluded (t : ℕ) (hit : Full158.qualifies (t%729)) :
    ¬LeastFailingReturn (Side.home t) := Full158.excluded hit

theorem control_twelve (t : ℕ) (row : t%2^238=First158.index) (tag : t%243=137) (h : ℕ) :
    Side.By t 12 h ↔ 415 ≤ h := Full158.stable137 row tag h

theorem selected_twelve {r t : ℕ} (pick : Side.selected r 6 t) (long : 156 ≤ r) :
    ¬Side.By t 12 (20+2*r+78) := by
  have seg := ClockGap.restrict pick (by unfold Side.width; omega : 78 ≤ Side.width r)
  have tag := pick.2
  change 729 ∣ 32*t+3 at tag
  have exactTag : t%729=615 := by omega
  intro yes
  have hit := (Full158.fall12 seg long le_rfl).mp yes
  rw [exactTag] at hit
  exact (by unfold Full158.early12; simp [Full158.at3,Full158.at19] :
    ¬Full158.early12 615 (ClockGap.whenAt r 78)) hit

theorem first_direct :
    6240032681 < 6325167101 ∧ 6240032681%12=5 ∧
    (collatzStep^[31]) 6240032681=6325167101 ∧ Reverse.oddMoves 6240032681 31=12 :=
  Full158.forward 0

theorem two_questions (k : ℕ) :
    Allowance.EarlyDecides (3^137*2^249) ∧ ¬Allowance.Decides k (3^137*2^249) ∧
    ¬Allowance.EarlyDecides (2^250) ∧ Allowance.Decides k (2^250) := by
  rw [Allowance.early_modulus,Allowance.exact_modulus,Allowance.early_modulus,Allowance.exact_modulus]
  decide +kernel

#print axioms AllowanceClient.arbitrary_allowance
#print axioms AllowanceClient.all_three
#print axioms AllowanceClient.control
#print axioms AllowanceClient.two_questions
#print axioms AllowanceClient.control_exact
#print axioms AllowanceClient.complete_deadline
#print axioms AllowanceClient.selected_floor
#print axioms AllowanceClient.sharp
#print axioms AllowanceClient.selected_twelve
#print axioms AllowanceClient.first_direct
#print axioms AllowanceClient.excluded
#print axioms AllowanceClient.control_twelve
end AllowanceClient
