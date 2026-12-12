import CollatzMarks.Mixed.Sample

/-! Separate kernel computation. The generator supplies only proposals. -/
namespace MixedCensus
open CollatzMarks CollatzMarks.Mixed CollatzMarks.Mixed.Sample

set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

theorem prices : ∀ w ∈ (⟨1110,[]⟩::menu), priced (PairArrival.addresses 7 12) w := by
  decide +kernel

theorem hint_priced : ∀ w ∈ picks, priced (PairArrival.addresses 7 12) w := by
  intro w mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  apply prices
  unfold choose
  cases eq : menu[i]? with
  | none => exact List.mem_cons_self
  | some b =>
    obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp eq
    exact List.mem_cons_of_mem _ (eq ▸ List.getElem_mem h)

theorem total : capacity picks=5098531 := by decide +kernel

/-- A count alone says nothing about admissibility. This is used with
`all_checks` below, which validates the proposed routes on every row. -/
theorem limit : IntervalMap.period 18 7=1146617856 ∧ (cells 18 7 12 picks).card≤5098531 :=
  ⟨by decide, (size 18 hint_priced).trans total.le⟩

theorem all_checks : aligned 18 7 1027 (PairArrival.rows 18) picks=true := by
  decide +kernel

theorem enough : CollatzTarget ↔ ∀ n>8957952, allowed 18 7 12 picks n → IntervalMap.Good n :=
  reduction all_checks 12

#print axioms limit
#print axioms enough
end MixedCensus
