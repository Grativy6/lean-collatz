import CollatzMarks.ClockGap.Tariff

/-! The result, when present, has two fields.
The first is a time measured from the top. The second is the
least nonnegative odd allowance that buys that time. -/
namespace CollatzMarks.ClockGap
open Side
variable {r k t s d h : ℕ}

instance : Decidable (fifth r) := by unfold fifth;infer_instance
instance : Decidable (seventh r) := by unfold seventh;infer_instance
instance : Decidable (eleventh r) := by unfold eleventh;infer_instance

def quoteRow (r : ℕ) : Option (ℕ × ℕ) :=
  if fifth r then some (5,reserve r)
  else if seventh r then some (7,reserve r)
  else if eleventh r then some (11,reserve r)
  else none

theorem quoted (pick : selected r k t) (ok : quoteRow r=some (s,d)) :
    (∀ h, By t 6 h ↔ whenAt r s≤h) ∧
    (∀ a, By t a (whenAt r s) ↔ d≤a) := by
  unfold quoteRow at ok
  split at ok
  · next is5 =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact ⟨fun _ => at_five pick is5,fun _ => cost_five pick is5⟩
  split at ok
  · next is7 =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact ⟨fun _ => at_seven pick is7,fun _ => cost_seven pick is7⟩
  split at ok
  · next is11 =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact ⟨fun _ => at_eleven_steps pick is11,fun _ => cost_eleven pick is11⟩
  contradiction

theorem scope (ok : quoteRow r=some (s,d)) : 3≤r ∧ r≤27 ∧ 0<s ∧ s≤11 ∧ s<width r := by
  unfold quoteRow at ok
  unfold width
  split at ok
  · next f => have := Prod.mk.inj (Option.some.inj ok);unfold fifth at f;omega
  split at ok
  · next g => have := Prod.mk.inj (Option.some.inj ok);unfold seventh at g;omega
  split at ok
  · next u => have := Prod.mk.inj (Option.some.inj ok);unfold eleventh at u;omega
  contradiction

private theorem listCheck : ∀ r∈List.range 28,
    ∀ sd∈(quoteRow r).toList, (sd.2=0 ∨ sd.2=6) ∧
      (sd.2=6 ↔ table r=some (r+sd.1)) := by decide +kernel

theorem explains (pick : selected r k t) (ok : quoteRow r=some (s,d)) :
    (d=0 ∨ d=6) ∧
    (d=6 ↔ fresh (home t) (visitor t) (whenAt r s)) := by
  obtain ⟨lo,hi,pos,_,short⟩ := scope ok
  have h := listCheck r (List.mem_range.mpr (by omega))
  rw [ok] at h
  rw [lookup pick lo (by omega) pos short]
  exact h (s,d) (by simp)

end CollatzMarks.ClockGap
