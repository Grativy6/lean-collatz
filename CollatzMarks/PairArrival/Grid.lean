import CollatzMarks.PairArrival.Binary

/-! Both filters constrain the same half k of the first failed pair. -/
namespace CollatzMarks.PairArrival
open IntervalMap Finset

def allowed (b d h n : ℕ) :=
  n%2=0 ∧ n/2%2^b ∈ rows b ∧ n/2%3^d ∈ addresses d h

instance (b d h n : ℕ) : Decidable (allowed b d h n) := by unfold allowed;infer_instance

def cells (b d h : ℕ) := (range (period b d)).filter (allowed b d h)

theorem periodic (b d h n : ℕ) : allowed b d h (n%period b d) ↔ allowed b d h n := by
  unfold allowed period
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..),Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_mul_right ..),Nat.mod_mod_of_dvd _ (dvd_mul_left ..)]

theorem count (b d h : ℕ) : (cells b d h).card≤(rows b).length*(addresses d h).length := by
  apply cap_two
  intro n hn
  obtain ⟨le,ok⟩ := mem_filter.mp hn
  exact ⟨mem_range.mp le,ok⟩

theorem necessary {n : ℕ} (bad : First n) (b d h : ℕ) : allowed b d h n := by
  obtain ⟨k,fail,rfl⟩ := first_minimum.mp bad
  rw [allowed,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact ⟨by omega,binary fail b,survives fail d h⟩

theorem prior {b d h n : ℕ} (ok : allowed b d h n) : Incoming.allowed b d h n :=
  ⟨ok.1,(List.mem_filter.mp ok.2.1).1,(List.mem_filter.mp ok.2.2).1⟩

theorem reduction (b d h : ℕ) : CollatzTarget ↔
    ∀ n>8957952, allowed b d h n → Good n := by
  refine ⟨fun all n pos _ => .inl (all _ (by omega)),?_⟩
  intro rule
  apply first_iff.mpr
  intro n least
  apply least.bad
  apply rule n _ (necessary least b d h)
  obtain ⟨k,bad,rfl⟩ := first_minimum.mp least
  have := bad.large
  omega

end CollatzMarks.PairArrival
