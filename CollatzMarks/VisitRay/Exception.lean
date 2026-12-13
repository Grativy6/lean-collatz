import CollatzMarks.VisitRay.Six

/-! A small global exception. On every floor above 5, 128 is
a sharp modulus for the zero-allowance question at tick six.
With 5 admitted no positive modulus can work, even with more time. -/
namespace CollatzMarks.VisitRay
open Reverse
variable {d i k m n x y : ℕ}

theorem first (d i : ℕ) : ¬By 5 d i := by
  rintro ⟨p,low,mark,_⟩
  omega

theorem loop_lift (k : ℕ) : Ready (5+192*k) 0 6 (5+144*k) 3 := by
  have same : Ready 5 0 6 5 3 := by unfold Ready; decide +kernel
  have m : stride 5 0 6 = 192 := by decide +kernel
  have v : velocity 5 0 6 5 3 = 144 := by decide +kernel
  simpa only [target,guest,m,v] using same.up k

theorem support (pos : 0<k) (late : 6 ≤ i) (d : ℕ) : By (5+192*k) d i := by
  obtain ⟨mark,tie,cost⟩ := loop_lift k
  exact ⟨_,by omega,mark,6,late,3,tie,by omega⟩

def Reads (floor d i m : ℕ) :=
  ∀ x y, floor<x → floor<y → x%12=5 → y%12=5 → x%m=y%m →
    (By x d i ↔ By y d i)

theorem no_modulus (late : 6 ≤ i) (d : ℕ) (pos : 0<m) : ¬Reads 0 d i m := by
  intro reader
  have same : 5%m=(5+192*m)%m := (Nat.add_mul_mod_self_right 5 192 m).symm
  exact first d i ((reader 5 (5+192*m) (by decide) (by omega) (by decide) (by omega) same).mpr
    (support pos late d))

private theorem stride64 (h : ¬128 ∣ m) : ∃ k, m*k%128=64 := by
  have table : ∀ r ∈ List.range 128, r=0 ∨ ∃ k ∈ List.range 65, r*k%128=64 := by
    decide +kernel
  have nz : m%128≠0 := mt Nat.dvd_iff_mod_eq_zero.mpr h
  obtain ⟨k,_,hit⟩ := (table _ (List.mem_range.mpr (Nat.mod_lt m (by decide)))).resolve_left nz
  exact ⟨k,by rwa [Nat.mod_mul_mod] at hit⟩

theorem sharp : Reads 5 0 6 m ↔ 128 ∣ m := by
  constructor
  · intro read
    by_contra bad
    obtain ⟨k,hk⟩ := stride64 bad
    let z := 53+3*(m*k)
    have mark : z%12=5 := by unfold z;omega
    have yes : By 53 0 6 := (six_iff (by decide) (by decide)).mpr (by decide +kernel)
    have no : ¬By z 0 6 := by
      rw [six_iff mark (by decide),answer,if_pos rfl,show z%384=245 by unfold z;omega]
      exact fun h => (by decide : 245 ∉ sixResidues) h.2
    have same : 53%m=z%m := by
      unfold z;rw [Nat.mul_left_comm,Nat.add_mul_mod_self_left]
    exact no ((read 53 z (by decide) (by unfold z;omega) (by decide) mark same).mp yes)
  intro div x y hx hy mx my eq
  have congr : x%128=y%128 := (show x ≡ y [MOD m] from eq).of_dvd div
  rw [six_iff mx (by decide),six_iff my (by decide),answer,answer,if_pos rfl,if_pos rfl,
    show x%384=y%384 by omega]
  simp [hx.ne',hy.ne']

end CollatzMarks.VisitRay
