import CollatzMarks.HistoryPrice.Gate
import CollatzMarks.Cluster.Descent

/-! Compare to the current exit screen and one-step descent
on the very same input. -/
namespace CollatzMarks.Cluster.Repeated
open RunPair

theorem meet_at {x w : ℕ} (nearby : near x w) :
    ∃ i, (i=1 ∨ i=2) ∧ arrival i x=w ∧
      (collatzStep^[2*i+delay i x]) x=w := by
  rcases nearby with a|b
  · exact ⟨1,.inl rfl,a,(ordinary ..).trans a⟩
  exact ⟨2,.inr rfl,b,(ordinary ..).trans b⟩

theorem compare {n : ℕ} (u : n%3≠0) (d : ℕ) :
    let v := arrival d n
    pick v≤best v ∧ pick v%3≠0 ∧
      ∃ i, (i=1 ∨ i=2) ∧ (collatzStep^[2*d+delay d n]) n=
        (collatzStep^[2*i+delay i (pick v)]) (pick v) := by
  intro v
  have good : v%3≠0 := by
    unfold v arrival
    induction d with
    | zero => exact u
    | succ d ih => rw [Function.iterate_succ_apply'];exact forward ih
  obtain ⟨visit,unit,_⟩ := minimum good
  obtain ⟨i,small,_,clock⟩ := meet_at visit
  exact ⟨min_le_left _ _,unit,i,small,(ordinary ..).trans clock.symm⟩

/-- Replace the one-level bound by the best one-or-two-level bound
on precisely the same domain. No assertion that a drop always occurs. -/
theorem descent_two (depth : ℕ → ℕ) :
    CollatzTarget ↔ ∀ q, retained (depth q) q →
      ∃ k, pick ((jump^[k]) (27*q+20)) < Exit.start q := by
  constructor
  · intro ok q live
    obtain ⟨k,lt⟩ := (descent depth).mp ok q live
    exact ⟨k,(min_le_left _ _).trans_lt lt⟩
  intro check
  apply LeastUnitFailure.iff_none.mpr
  intro n fail
  obtain ⟨q,same,pass,yes,no⟩ := Exit.obstruction fail
  obtain ⟨k,lt⟩ := check _ (picked fail same pass yes no _)
  have dec := Exit.read_source (pass 0)
  rw [same] at lt dec
  obtain ⟨eq,u,_⟩ := price ((Origin.exact_source ..).mp dec)
  obtain ⟨_,unit,i,_,hit⟩ := compare u (k+1)
  have endEq : arrival (k+1) n=(jump^[k]) (27*q+20) := by
    rw [arrival,Function.iterate_succ_apply,eq]
  rw [←endEq] at lt
  exact fail.no_meeting lt unit ⟨_,_,hit⟩

end CollatzMarks.Cluster.Repeated
