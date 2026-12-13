import CollatzMarks.Full158.Join
import CollatzMarks.Full158.Gates

/-! On the full even line 852989 the first twenty ordinary steps
at allowance twelve have three possible first entry times. -/
namespace CollatzMarks.Full158
open ClockGap
variable {t h : ℕ}

def early12 (r h : ℕ) :=
  r=706 ∨ (r ∈ at3 ∧ 3 ≤ h) ∨ (r ∈ at19 ∧ 19 ≤ h)

theorem quick (hit : t%729 ∈ at3) (h : ℕ) :
    Side.By t 12 h ↔ 3 ≤ h := by
  refine ⟨fun yes => ?_,fun le => by_later le (by_three hit)⟩
  by_contra! before
  exact gate_ok (gates.1 _ hit) (at_two t) (by_later (by omega) yes)

theorem slow (hit : t%729 ∈ at19) (h : ℕ) :
    Side.By t 12 h ↔ 19 ≤ h := by
  refine ⟨fun yes => ?_,fun le => by_later le (by_nineteen hit)⟩
  by_contra! before
  exact gate_ok (gates.2 _ hit) (at_eighteen t) (by_later (by omega) yes)

theorem early_ok (le : h ≤ 20) : Side.By t 12 h ↔ early12 (t%729) h := by
  constructor
  · intro hit
    have mem := necessary (Allowance.back_one (by_later le hit))
    rcases mem with now|a|b
    · exact .inl now
    · exact .inr (.inl ⟨a,(quick a _).mp hit⟩)
    exact .inr (.inr ⟨b,(slow b _).mp hit⟩)
  rintro (direct|⟨a,e⟩|⟨b,e⟩)
  · exact by_later (Nat.zero_le _) ((direct_iff le_rfl).mpr ⟨rfl,direct⟩)
  · exact (quick a _).mpr e
  exact (slow b _).mpr e

theorem at_twenty : Side.By t 12 20 ↔ qualifies (t%729) := by
  rw [early_ok le_rfl]; simp [early12,qualifies]

theorem excluded (row : qualifies (t%729)) : ¬LeastFailingReturn (Side.home t) := by
  obtain ⟨p,lt,mark,i,_,j,go,_⟩ := at_twenty.mpr row
  exact fun bad => bad.no_smaller_meeting lt mark ⟨i,j,go.symm⟩

def roster := (List.range 729).filter fun r => decide (qualifies r)
def extra := roster.filter fun r => decide (r%243≠53 ∧ r%243≠150)

set_option maxRecDepth 8192 in
theorem counts :
    roster.length=23 ∧ at3.length=11 ∧ at19.length=11 ∧ extra.length=17 ∧
    (extra.filter fun r => decide (r ∈ at3)).length=8 ∧
    (extra.filter fun r => decide (r ∈ at19)).length=8 := by decide +kernel

end CollatzMarks.Full158
