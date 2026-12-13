import CollatzMarks.LocalFloor.Motion

/-! Apply the price corresponding to the actual state modulo 27
at each prefix, on the original addresses still in play. -/
namespace CollatzMarks.LocalFloor
open Finset Thin
variable {n a d k : ℕ}

def passes (d n : ℕ) := ∀ j≤d, bar j (digit (11+j) n) ≤ odds (11+j) n
instance : Decidable (passes d n) := by unfold passes;infer_instance

theorem same (d n k : ℕ) : passes d (period d*k+n) ↔ passes d n := by
  unfold passes
  apply forall_congr'
  intro j
  apply forall_congr'
  intro small
  rw [(gate_shift n k small).2,(gate_shift n k small).1]

theorem rotate (d n : ℕ) : passes d (period d+n) ↔ passes d n := by
  simpa only [Nat.mul_one] using same d n 1

theorem old_score (h : passes d (start a k)) : SievePath.alive a d k :=
  fun j small => (stronger _ _).trans (h j small)

theorem pays (unit : n%3≠0) (fail : ¬passes d n) : Resolved n := by
  by_contra bad
  exact fail (fun j _ => enough unit bad j)

theorem target : CollatzTarget ↔ ∀ a<4478976, key a∈live → ∀ k, ∃ d, ¬passes d (start a k) := by
  constructor
  · intro all a le keep k
    have yes : key (start a k)∈live := by rwa [fixed]
    obtain ⟨d,fail⟩ := SievePath.all_prefixes.mp all a le k ((read _).mp yes).1
    exact ⟨d,fun h => fail (old_score h)⟩
  intro exits
  apply SievePath.conclude
  intro a small k cand unit
  by_cases done : covered (start a k)
  · exact .inr (smaller done)
  have keep := (read _).mpr ⟨cand,done⟩
  rw [fixed] at keep
  obtain ⟨d,off⟩ := exits a small keep k
  exact pays unit off

theorem mod_shift (a k d : ℕ) :
    passes d (start a (k%2^d)) ↔ passes d (start a k) := by
  rw [←same d (start a (k%2^d)) (k/2^d),
    show period d*(k/2^d)+start a (k%2^d)=start a k by
      unfold period start
      rw [Nat.mul_assoc,Nat.add_left_comm,←Nat.mul_add,Nat.div_add_mod]]

theorem absorbed (h : k%2^33=SievePath.key) (deep : 33≤d) :
    ¬passes d (start 236201 k) := by
  intro ok
  have at33 := (mod_shift 236201 k 33).mpr (fun j le => ok j (le.trans deep))
  rw [h] at at33
  exact (by decide +kernel : ¬passes 33 (start 236201 SievePath.key)) at33

theorem contained (h : passes d (start a k)) : k%2^d∈SievePath.screen a d := by
  have s : k%2^d∈SievePath.survivors a d :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
      old_score ((mod_shift _ _ _).mpr h)⟩
  unfold SievePath.screen
  split
  · next e =>
    obtain ⟨rfl,deep⟩ := e
    refine mem_filter.mpr ⟨s,?_⟩
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 deep)]
    exact fun he => absorbed he deep h
  exact s

end CollatzMarks.LocalFloor
