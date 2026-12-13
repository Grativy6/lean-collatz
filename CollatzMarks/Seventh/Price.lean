import CollatzMarks.Seventh.Reader

/-! Keep the fourteen misses from price twelve, and read at most two
additional trits. Zero is an unresolved reading through price 14. -/
namespace CollatzMarks.Seventh
open VisitRay Thin
variable {s k d : ℕ}

def branch (s k : ℕ) := start 231413 (s+729*k)

def firstPrice (s k : ℕ) : ℕ :=
  if (s=361 ∧ k%3≠2) ∨ (s=223 ∧ k%3=2) then 13
  else if s=361 ∨ (s=223 ∧ k%9=0) ∨ (s=331 ∧ k%9=4) ∨
    (s=385 ∧ k%9=1) ∨ (s=709 ∧ k%9 ∈ [1,3,5]) then 14
  else 0

theorem below (ok : s∈indices) (k : ℕ) : ¬By (branch s k) 12 7 := by
  have small : s<729 := (by decide +kernel : ∀ i ∈ indices, i<729) s ok
  exact (fourteen _).mpr (by rwa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
set_option Elab.async false in
theorem measured : ∀ s ∈ indices, ∀ k ∈ List.range 9,
    (probe (branch s k) 13 7=true ↔ firstPrice s k=13) ∧
    (probe (branch s k) 14 7=true ↔ firstPrice s k≠0) := by
  intro x hx
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst x; as_aux_lemma => decide +kernel

end CollatzMarks.Seventh
