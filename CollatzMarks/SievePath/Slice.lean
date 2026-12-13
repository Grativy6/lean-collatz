import CollatzMarks.SievePath.Count

/-! Count a single fixed low-bit branch after all prefix tests.
The initial mass is zero if the branch already failed. -/
namespace CollatzMarks.SievePath
open Finset Thin
variable {a h v d : ℕ}

def slice (a h v d : ℕ) :=
  (survivors a d).filter fun k => k%2^h=v

theorem seed (small : v<2^h) (a B : ℕ) :
    (if alive a h v then B^score a h v else 0)=
    ∑ k ∈ survivors a h with k%2^h=v, B^score a h k := by
  have eq : (survivors a h).filter (fun k => k%2^h=v) =
      if alive a h v then {v} else ∅ := by
    ext k
    simp only [survivors,mem_filter,mem_range]
    by_cases low : k<2^h
    · rw [Nat.mod_eq_of_lt low]
      split <;> simp <;> grind
    split <;> simp <;> grind
  rw [eq];split <;> simp

theorem slice_count (small : v<2^h) (a d : ℕ) :
    (slice a h v (h+d)).card =
    packed (2^(h+d+1)+1) h
      (if alive a h v then (2^(h+d+1)+1)^score a h v else 0) d % 2^(h+d+1) := by
  let f := fun i => i%2^h=v
  have hold : ∀ j≥h, ∀ k, f (2^j+k) ↔ f k := by
    intro j ge k
    unfold f
    have eq : 2^j+k ≡ k [MOD 2^h] := Nat.add_modEq_right_iff.mpr (pow_dvd_pow 2 ge)
    rw [show (2^j+k)%2^h=k%2^h from eq]
  have high : 2^(h+d)<2^(h+d+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have low : (slice a h v (h+d)).card≤2^(h+d) :=
    (card_filter_le _ _).trans ((card_filter_le _ _).trans_eq (card_range _))
  have eq := unpacked (slice a h v (h+d)) (score a (h+d)) (B:=2^(h+d+1)+1) (by omega)
  rw [Nat.add_sub_cancel] at eq
  rw [exact (by omega) a f hold (seed small _ _)]
  exact eq.symm

theorem early_empty (bad : ¬alive a h v) (le : h≤d) : slice a h v d=∅ := by
  apply eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨old,eq⟩ := mem_filter.mp hk
  have yes := (mem_filter.mp old).2
  exact bad (eq ▸ (periodic a h k).mpr (fun i low => yes _ (low.trans le)))

end CollatzMarks.SievePath
