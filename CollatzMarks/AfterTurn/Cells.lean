import CollatzMarks.AfterTurn.Scan

namespace CollatzMarks.AfterTurn
open IntervalMap Finset

def allow (b d h n : ℕ) :=
  n%2=0 ∧ n/2%2^b ∈ kept b ∧ n/2%3^d ∈ trits d h

instance (b d h n : ℕ) : Decidable (allow b d h n) := by unfold allow;infer_instance

theorem read {n : ℕ} (least : First n) (b d h : ℕ) : allow b d h n := by
  obtain ⟨k,bad,rfl⟩ := first_minimum.mp least
  unfold allow
  rw [Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact ⟨by omega,survives bad b,bad.trits d h⟩

theorem prior {b d h n : ℕ} (yes : allow b d h n) : Allowed b d h n :=
  ⟨yes.1,(List.mem_filter.mp yes.2.1).1,yes.2.2⟩

theorem periodic (b d h n : ℕ) : allow b d h (n%period b d) ↔ allow b d h n := by
  unfold allow period
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..),Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_mul_right ..),Nat.mod_mod_of_dvd _ (dvd_mul_left ..)]

def cells (b d h : ℕ) := (range (period b d)).filter (allow b d h)

theorem bound (b d h : ℕ) : (cells b d h).card≤(kept b).length*(trits d h).length := by
  apply cap_by
  intro n hn
  obtain ⟨l,h⟩ := mem_filter.mp hn
  exact ⟨mem_range.mp l,h⟩

theorem target (b d h : ℕ) : CollatzTarget ↔ ∀ n>8957952, allow b d h n → Good n := by
  constructor
  · exact fun all n pos _ => .inl (all n (by omega))
  intro rule
  apply first_iff.mpr
  intro n least
  have low : 8957952<n := by
    obtain ⟨k,bad,rfl⟩ := first_minimum.mp least
    have := bad.large
    omega
  exact least.bad (rule n low (read least b d h))

set_option maxRecDepth 12000 in
theorem small : (cells 13 6 9).card≤100076 := by
  have l : (kept 13).length=254 := by decide +kernel
  have r : (trits 6 9).length=394 := by decide +kernel
  have c := bound 13 6 9
  rw [l,r] at c
  exact c

end CollatzMarks.AfterTurn
