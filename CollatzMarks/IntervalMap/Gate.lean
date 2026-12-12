import CollatzMarks.IntervalMap.Trits

/-! A necessary address for the first failed adjacent pair.
These are residues of a pair start, not return checkpoints. -/
namespace CollatzMarks.IntervalMap
open Finset

def period (b d : ℕ) := 2*(2^b*3^d)

def Allowed (b d h n : ℕ) :=
  n%2=0 ∧ n/2%2^b ∈ bits b ∧ n/2%3^d ∈ trits d h

instance (b d h n : ℕ) : Decidable (Allowed b d h n) := by unfold Allowed;infer_instance

theorem First.read {n : ℕ} (least : First n) (b d h : ℕ) : Allowed b d h n := by
  obtain ⟨k,bad,rfl⟩ := first_minimum.mp least
  unfold Allowed
  rw [Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact ⟨by omega,bad.bits b,bad.trits d h⟩

theorem periodic (b d h n : ℕ) :
    Allowed b d h (n%period b d) ↔ Allowed b d h n := by
  unfold Allowed period
  have l : 2^b∣2^b*3^d := dvd_mul_right ..
  have r : 3^d∣2^b*3^d := dvd_mul_left ..
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..),Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ l,Nat.mod_mod_of_dvd _ r]

def residues (b d h : ℕ) := (range (period b d)).filter (Allowed b d h)

/-- Count with a pair of labels. Only injectivity is needed for the upper bound. -/
theorem cap_two (b d : ℕ) (labels other : List ℕ) (pool : Finset ℕ)
    (valid : ∀ n ∈ pool, n<period b d ∧ n%2=0 ∧ n/2%2^b∈labels ∧ n/2%3^d∈other) :
    pool.card ≤ labels.length*other.length := by
  have cop : Nat.Coprime (2^b) (3^d) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  let f := fun n : ℕ => (n/2%2^b,n/2%3^d)
  have mem (n : ℕ) (hn : n∈pool) :
      f n ∈ labels.toFinset ×ˢ other.toFinset := by
    obtain ⟨_,_,p,q⟩ := valid n hn
    exact mem_product.mpr ⟨List.mem_toFinset.mpr p,List.mem_toFinset.mpr q⟩
  have inj : Set.InjOn f (↑pool) := by
    intro n hn m hm eq
    obtain ⟨ln,en,_⟩ := valid n hn
    obtain ⟨lm,em,_⟩ := valid m hm
    have same := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      (show n/2 ≡ m/2 [MOD 2^b] ∧ n/2 ≡ m/2 [MOD 3^d] from Prod.mk.inj eq)
    unfold period at ln lm
    have := same.eq_of_lt_of_lt (by omega) (by omega)
    omega
  have le := Finset.card_le_card_of_injOn f mem inj
  rw [card_product] at le
  exact le.trans (Nat.mul_le_mul (List.toFinset_card_le _) (List.toFinset_card_le _))

theorem cap_by (b d h : ℕ) (labels : List ℕ) (pool : Finset ℕ)
    (valid : ∀ n ∈ pool, n<period b d ∧ n%2=0 ∧ n/2%2^b∈labels ∧ n/2%3^d∈trits d h) :
    pool.card ≤ labels.length*(trits d h).length := by
  exact cap_two b d labels (trits d h) pool valid

theorem cap (b d h : ℕ) :
    (residues b d h).card ≤ (bits b).length*(trits d h).length := by
  apply cap_by
  intro n hn
  obtain ⟨l,h⟩ := mem_filter.mp hn
  exact ⟨mem_range.mp l,h⟩

/-- It suffices to find one convergent member in each of the remaining
pairs, beyond twice the checked floor for the single minimum. -/
theorem remaining (b d h : ℕ) : CollatzTarget ↔
    ∀ n>8957952, Allowed b d h n → Good n := by
  constructor
  · exact fun all n pos _ => .inl (all n (by omega))
  intro rule
  apply first_iff.mpr
  intro n least
  have low : 8957952<n := by
    obtain ⟨k,bad,rfl⟩ := first_minimum.mp least
    have := bad.large
    omega
  exact least.bad (rule n low (least.read b d h))

set_option maxRecDepth 12000 in
theorem small_grid : period 13 6=11943936 ∧ (residues 13 6 9).card≤117018 := by
  have l : (bits 13).length=297 := by decide +kernel
  have r : (trits 6 9).length=394 := by decide +kernel
  have c := cap 13 6 9
  rw [l,r] at c
  exact ⟨by decide,c⟩

end CollatzMarks.IntervalMap
