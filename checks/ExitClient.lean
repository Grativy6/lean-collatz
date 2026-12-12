import CollatzMarks

/-! The first three comparisons keep the supplied index fixed. The ordinary witnesses are separate from the counts. -/
namespace ExitClient
open CollatzMarks CollatzMarks.Mirror.Seventeen CollatzMarks.ExitBudget CollatzMarks.Reverse Finset
open CollatzMarks.Mirror.At53 (units)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem early : ¬Within (source 6) 33 37 ∧ Within (source 6) 35 36 := by
  rw [within_iff,step33_more,step33,within_iff,fixed35 le_rfl (by decide)]
  simp only [units,mem_filter,mem_range]
  decide +kernel

theorem late : ¬Within (source 396) 35 37 ∧ Within (source 396) 36 36 := by
  rw [within_iff,fixed35 (by decide) le_rfl,within_iff,fixed36 le_rfl (by decide)]
  simp only [units,alternatives,mem_filter,mem_range]
  decide +kernel

theorem still_open : ¬Within (source 0) 37 37 := by
  rw [result_iff (r:=17) (u:=172282403051149) le_rfl (by decide +kernel)
    (by decide) (by decide) le_rfl]
  simp only [results,mem_union,mem_product,region,mem_singleton,units,alternatives,mem_range,mem_filter]
  decide +kernel

theorem direct :
    381254642639322906623 < source 6 ∧ 381254642639322906623%3≠0 ∧
    (collatzStep^[32]) 381254642639322906623=(collatzStep^[35]) (source 6) ∧
    oddMoves 381254642639322906623 32=16 ∧ oddMoves (source 6) 35=17 := by decide +kernel

theorem auxiliary :
    23103386380957669191727 < source 396 ∧ 23103386380957669191727%3≠0 ∧
    (collatzStep^[126]) 23103386380957669191727=(collatzStep^[36]) (source 396) ∧
    oddMoves 23103386380957669191727 126=53 ∧ oddMoves (source 396) 36=18 := by decide +kernel

theorem excluded : ¬LeastUnitFailure (source 6) ∧ ¬LeastUnitFailure (source 396) :=
  ⟨(within_iff.mp early.2).removes,(within_iff.mp late.2).removes⟩

theorem beyond (e B : ℕ) :
    CollatzTarget ↔ ∀ j u, B<j → j ≡ 0 [MOD 729] →
      source j+1=2^(17+e)*u → u%2=1 →
      ¬Within (source j) (2*(17+e)+3) 37 → ReachesOne (source j) :=
  silent_target (j:=0) (by simp only [region,mem_union,units,alternatives,mem_filter,mem_range];decide +kernel) e B

#print axioms early
#print axioms late
#print axioms still_open
#print axioms direct
#print axioms auxiliary
#print axioms excluded
#print axioms beyond
#print axioms result_count
#print axioms result_iff
#print axioms fixed_counts
#print axioms pair_clock
#print axioms unique_time
#print axioms toll21

end ExitClient
