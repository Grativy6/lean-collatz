import CollatzMarks.Shift.Event
import CollatzMarks.Shift.Coverage

/-! Extra tests on the decoded original input. The second test is
restricted to the old first return, duration 8 at excess 10. -/
namespace CollatzMarks.ShiftPrice
open Swap Roll

def kept (d q : ℕ) : Prop :=
  Front.retained d q ∧ ¬cut (Exit.start q) ∧
  (Exit.excess q=10 → q%64=4 → ¬options (Exit.start q) 18)

theorem kept_earlier {d q i : ℕ} (h : kept d q) (small : i≤d) : kept i q :=
  ⟨⟨⟨Exit.earlier h.1.1.1 small,h.1.1.2⟩,h.1.2⟩,h.2⟩

theorem first_return {q : ℕ} (low : q%64=4) : Return q 8 (9*(q/64)) := by
  have eq : q=16*(4*(q/64))+4 := by omega
  have common (z : ℕ) : Return (16*(4*z)+4) 8 (9*z) :=
    Return.a _ 0 (108*z+9) _ (by ring) (by ring)
  have visit := common (q/64)
  rw [←eq] at visit
  exact visit

theorem needed {n q : ℕ} (fail : LeastUnitFailure n)
    (same : Exit.start q=n) (d : ℕ) (live : Front.retained d q) : kept d q := by
  refine ⟨live,by rw [same];exact no_cut fail,?_⟩
  intro cost low yes
  have event := event_of_front live (first_return low) (by omega)
  have result := event.recover ⟨cost,yes⟩
  rw [same] at result
  rcases result with done|⟨x,lt,u,meet⟩
  · exact fail.bad done
  · exact fail.no_meeting lt u meet

theorem obstruction (bad : ¬CollatzTarget) :
    ∃ q, (∀ d, kept d q) ∧ ReachesOne (right q) ∧ ¬ReachesOne (left q) := by
  obtain ⟨n,fail⟩ : ∃ n, LeastUnitFailure n := by
    by_contra! none
    exact bad (LeastUnitFailure.iff_none.mpr none)
  obtain ⟨q,same,all,yes,no⟩ := Exit.obstruction fail
  exact ⟨q,fun d ↦ needed fail same d (Front.necessary fail same all yes no d),yes,no⟩

/-- Exiting this refined filter on every fixed input would suffice.
The construction below will show that no fixed observation depth suffices. -/
theorem fixed : CollatzTarget ↔ ∀ q, ∃ d, ¬kept d q := by
  constructor
  · intro h q
    obtain ⟨d,no⟩ := Front.fixed.mp h q
    exact ⟨d,fun e ↦ no e.1⟩
  intro exits
  by_contra bad
  obtain ⟨q,retain,_⟩ := obstruction bad
  obtain ⟨d,no⟩ := exits q
  exact no (retain d)

theorem transfer (depth : ℕ → ℕ) :
    CollatzTarget ↔ ∀ q, kept (depth q) q → ReachesOne (right q) → ReachesOne (left q) := by
  constructor
  · intro h q _ _
    exact h _ (by unfold left;omega)
  intro test
  by_contra bad
  obtain ⟨q,ok,yes,no⟩ := obstruction bad
  exact no (test _ (ok _) yes)

end CollatzMarks.ShiftPrice
