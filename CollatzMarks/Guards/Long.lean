import CollatzMarks.Guards.GuardGate

/-! Ternary information is independent of the binary address in the
sense of the Chinese remainder theorem. Each allowed pair represents
a full residue class. -/
namespace CollatzMarks.Guards

open Finset

def ternary : Finset ℕ := {1,4,5,7,10,14,16,19,23,25}

def codes (d : ℕ) := (accepted 8 d) ×ˢ ternary

theorem ternary_iff (n : ℕ) : n%27 ∈ ternary ↔
    (n%3=1 ∨ n%9=5) ∧ (n%9=4 → n%27=4) := by
  simp only [ternary,mem_insert,mem_singleton]
  omega

/-- For unrestricted Collatz, use only the verified project floor.
A positive direct finish or a meeting below, with a unit, suffices. -/
theorem equivalent (d : ℕ) : CollatzTarget ↔
    ∀ n : ℕ, 4478976<n → (n%2^d,n%27) ∈ codes d → RunPair.Settled n := by
  constructor
  · intro all n high _
    exact .inl (all _ (by omega))
  · intro tests
    apply (target_iff d).mpr
    intro n high cls cond bits
    exact tests _ high (mem_product.mpr ⟨bits,(ternary_iff n).mpr ⟨by omega,cond⟩⟩)

/-- Membership really depends only on the stated finite receipt. -/
theorem same_code {n m d : ℕ} :
    (n%2^d,n%27)=(m%2^d,m%27) ↔ n ≡ m [MOD 2^d*27] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 27).pow_left d)]
  rw [Prod.mk.injEq]; rfl

set_option maxRecDepth 24576 in
set_option maxHeartbeats 8000000 in
theorem large_count :
    (accepted 8 148).card=7233409305282309787121423984071388471834 := by
  rw [accepted_count]
  decide +kernel

theorem rate : 133186*(codes 148).card < 2^148*27 := by
  rw [codes,card_product,large_count,show ternary.card=10 by decide]
  decide

end CollatzMarks.Guards
