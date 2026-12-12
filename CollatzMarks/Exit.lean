import CollatzMarks.PairGate
import CollatzMarks.Guards.Mass

/-! A question in the exit parameter alone. Decode the original start,
then evaluate both complementary tests on the actual start and pair. -/

namespace CollatzMarks.Exit
open Origin RunPair
open private reachable from CollatzMarks.Thin

def start (q : ℕ) := ((decode q).getD (0,0)).1
def excess (q : ℕ) := ((decode q).getD (0,0)).2

def Pass (d q : ℕ) : Prop :=
  PairGate.active q ∧ 4478976 < start q ∧
  Trade.hold q (excess q) ∧ start q % 27 ∈ Guards.ternary ∧
  Guards.read 8 (start q) d ≠ Guards.Mode.out

instance (d q : ℕ) : Decidable (Pass d q) := by unfold Pass;infer_instance

theorem read_source {d q : ℕ} (h : Pass d q) :
    decode q=some (start q,excess q) := by
  rcases e : decode q with _|⟨n,r⟩
  · have big := h.2.1
    simp [start,e] at big
  · simp [start,excess,e]

theorem accepted {d q : ℕ} (h : Pass d q) : start q % 2^d ∈ Guards.accepted 8 d :=
  Guards.accepted_iff.mpr h.2.2.2.2

theorem earlier {d q i : ℕ} (h : Pass d q) (le : i≤d) : Pass i q :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,Guards.previous_live le h.2.2.2.2⟩

theorem leaves {q : ℕ} (done : ReachesOne (18*q+13)) : ∃ d, ∀ i≥d, ¬Pass i q := by
  by_cases exists_d : ∃ d, Pass d q
  · obtain ⟨d,ok⟩ := exists_d
    have e := (Origin.replay (read_source ok)).2.2.2.1
    obtain ⟨j,hj⟩ := reachable (start q) (excess q+3)
    have finish : ReachesOne (start q) := by rw [←reachesOne_iterate_iff _ j,hj,e];exact done
    obtain ⟨t,out⟩ := Guards.eventual finish
    exact ⟨t,fun i hi pass => out i hi (Finset.mem_product.mpr ⟨accepted pass,pass.2.2.2.1⟩)⟩
  · exact ⟨0,fun i _ p => exists_d ⟨i,p⟩⟩

/-- A failure would force one fixed q to pass at every depth. -/
theorem obstruction {n : ℕ} (fail : LeastUnitFailure n) :
    ∃ q, start q=n ∧ (∀ d, Pass d q) ∧ ReachesOne (3*q+2) ∧ ¬ReachesOne (18*q+13) := by
  obtain ⟨small,unit,_⟩ := partner_facts fail.mod_four
  obtain ⟨r,up,even⟩ := exit_exists fail.mod_four
  have diff := no_double fail up
  obtain ⟨q,a,b⟩ := one_even fail.mod_four up (by omega)
  have dec := recovers_failure fail up even a
  have src := (exact_source _ _ _).mp dec
  have origin : start q=n := by simp [start,dec]
  have run : excess q=r := by simp [excess,dec]
  refine ⟨q,origin,?_,?_,?_⟩
  · intro d
    unfold Pass
    rw [origin,run]
    refine ⟨PairGate.picked fail src,fail.above CollatzMarks.Cycle.checked_floor,
      Trade.necessary fail src,(Guards.ternary_iff n).mpr ⟨?_,?_⟩,Guards.unconditional fail d⟩
    · have := fail.phases
      omega
    · exact fun h => (surviving_parent fail h).1
  · obtain ⟨j,jh⟩ := reachable (partner n) (r+2)
    rw [←b,←jh,reachesOne_iterate_iff]
    exact fail.smaller _ small (by omega)
  · obtain ⟨j,jh⟩ := reachable n (r+3)
    rw [←a,←jh,reachesOne_iterate_iff]
    exact fail.bad

theorem transfer (depth : ℕ → ℕ) : CollatzTarget ↔
    ∀ q, Pass (depth q) q → ReachesOne (3*q+2) → ReachesOne (18*q+13) := by
  constructor
  · exact fun all q _ _ => all _ (by omega)
  · intro h
    apply LeastUnitFailure.iff_none.mpr
    intro _ fail
    obtain ⟨q,_,all,good,bad⟩ := obstruction fail
    exact bad (h q (all _) good)

/-- No growth schedule is needed in this equivalent formulation. -/
theorem fixed : CollatzTarget ↔ ∀ q, ∃ d, ¬Pass d q := by
  constructor
  · intro all q
    obtain ⟨d,out⟩ := leaves (q:=q) (all _ (by omega))
    exact ⟨d,out _ le_rfl⟩
  · intro stop
    apply LeastUnitFailure.iff_none.mpr
    intro _ fail
    obtain ⟨q,_,all,_⟩ := obstruction fail
    obtain ⟨d,h⟩ := stop q
    exact h (all d)

end CollatzMarks.Exit
