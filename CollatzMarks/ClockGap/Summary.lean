import CollatzMarks.ClockGap.Any

/-! A first meeting with one particular visitor and a first
meeting among all checkpoints are different questions. -/
namespace CollatzMarks.ClockGap
open Side
variable {t k r s h : ℕ}

theorem inside (pick : selected r k t) (long : 3≤r) :
    ¬By t (6+k) (whenAt r (lower r k)) ∧ By t 0 (whenAt r (upper r)) :=
  ⟨excluded pick long,included pick long⟩

theorem arbitrary {x : ℕ} (pos : 0<x) (m k B : ℕ) :
    let r := 6*m+2*k+8
    ∃ t>B, selected r k t ∧ Meet (home t) x ∧
      ¬By t (6+k) (whenAt r (2*m)) ∧ By t 0 (whenAt r (upper r)) ∧
      low r t<home t ∧ low r t%12=5 := by
  intro r
  obtain ⟨t,large,pick,meet⟩ := in_component pos r k B
  obtain ⟨no,yes⟩ := inside pick (by unfold r;omega)
  refine ⟨t,large,pick,meet,?_,yes,landing pick⟩
  exact fun h => no (by_later (by unfold whenAt lower r;omega) h)

theorem complete (pick : selected r k t) (long : 3≤r) :
    quoteRow r=none ↔ ¬By t 6 (whenAt r 12) := by
  rw [rest long,window pick long]
  omega

theorem at_158 (pick : selected 158 k t) :
    ¬By t 6 386 ∧ By t 6 415 ∧ By t 0 431 ∧
    (∀ j, Entrance.Seen (visitor t) (home t) 6 j ↔ 415≤j) := by
  have basic := forget pick
  have no : ¬By t 6 386 := excluded basic (by decide)
  have later : By t 0 431 := included basic (by decide)
  exact ⟨no,⟨_,(smaller t).1,(smaller t).2,
    (first158 pick le_rfl (by decide) _).mpr le_rfl⟩,later,first158 pick le_rfl (by decide)⟩

theorem no_predecessor (pick : selected r k t) (long : 3≤r)
    (stop : 0<s) (le : s<width r) (tag : locate r=some (r+s)) :
    ∀ i < whenAt r s, ∀ j, ¬persistent t i j := by
  have yes := (reports pick long stop le).mp tag
  exact fun i lt j persistentHit => yes.2 i lt ((stable_iff t i j).mp persistentHit).2

end CollatzMarks.ClockGap
