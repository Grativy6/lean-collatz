import CollatzMarks.Full158.Twelve
import CollatzMarks.Full158.Verdict

/-! The same fall argument now includes all twenty-three early
residues at allowance twelve. -/
namespace CollatzMarks.Full158
open ClockGap
variable {t r h : ℕ}

theorem fall12 (seg : segmentAt r 78 t) (long : 156 ≤ r) (le : h ≤ whenAt r 78) :
    Side.By t 12 h ↔ early12 (t%729) h := by
  rcases le_total h 20 with before|after
  · exact early_ok before
  have eq : Side.By t 12 h ↔ Side.By t 12 20 := by
    constructor
    · rintro ⟨p,lt,mark,hit⟩
      exact ⟨p,lt,mark,(through_78 seg long le_rfl lt mark).mp (hit.extend le)⟩
    exact by_later after
  rw [eq,at_twenty]
  simp [early12,qualifies,show 3≤h by omega,show 19≤h by omega]

theorem complete12 (bits : scope t) (le : h ≤ 415) :
    Side.By t 12 h ↔ early12 (t%729) h ∨ (h=415 ∧ right t) := by
  rcases lt_or_eq_of_le le with before|rfl
  · have prev : h ≤ 414 := by omega
    rw [fall12 (previous_cut bits) (by decide) prev]; simp [before.ne]
  by_cases row : right t
  · exact iff_of_true ((First158.charge row _).mpr (by decide)) (.inr ⟨rfl,row⟩)
  have back : Side.By t 12 415 ↔ Side.By t 12 414 :=
    ⟨odd_back bits row, by_later (by decide)⟩
  rw [back,fall12 (previous_cut bits) (by decide) (le_refl 414)]
  simp [row,early12]

theorem final12 (bits : scope t) :
    Side.By t 12 415 ↔ qualifies (t%729) ∨ right t := by
  rw [complete12 bits le_rfl]; simp [early12,qualifies]

theorem high_price (row : right t) (h : ℕ) :
    Side.By t 12 h ↔ early12 (t%729) h ∨ 415 ≤ h := by
  rcases le_total h 415 with le|late
  · rw [complete12 (to_scope row) le]
    have eq : 415 ≤ h ↔ h=415 := by omega
    rw [eq,and_iff_left row]
  exact iff_of_true (by_later late ((First158.charge row _).mpr (by decide))) (.inr late)

theorem stable137 (row : right t) (tag : t%243=137) (h : ℕ) :
    Side.By t 12 h ↔ 415 ≤ h := by
  have no : ¬qualifies (t%729) := by
    have small := Nat.mod_lt t (by decide : 0 < 729)
    have eq : t%729%243=137 := by rw [Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 729),tag]
    have cases : t%729=137 ∨ t%729=380 ∨ t%729=623 := by omega
    rcases cases with a|a|a <;> rw [a] <;> decide
  have fail : ¬early12 (t%729) h := by
    rintro (a|⟨a,_⟩|⟨a,_⟩)
    · exact no (.inl a)
    · exact no (.inr (.inl a))
    exact no (.inr (.inr a))
  rw [high_price row]; simp [fail]

end CollatzMarks.Full158
