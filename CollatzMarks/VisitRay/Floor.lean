import CollatzMarks.VisitRay.Permanent
import CollatzMarks.VisitRay.Exception

/-! One uniform interval of prices and deadlines valid above the
already checked floor. A positive reading there admits a single
visitor route at every index of the matched progression. -/
namespace CollatzMarks.VisitRay
open Reverse
variable {n d i g u m y : ℕ}

theorem fixed (mark : n%12=5) (margin : Margin n d i g u) (k : ℕ) :
    By (target n d i k) d i ↔ By n d i := by
  rw [exact_test (by omega : 0<n)]
  constructor
  · rintro ⟨p,j,link,small⟩
    rcases lt_or_ge (velocity n d i p j) (stride n d i) with slower|faster
    · exact already mark margin ⟨p,j,link,.inl slower⟩
    have hit := previous small faster (Nat.zero_le k)
    exact (at_base ..).mpr ⟨p,by simpa [guest,target] using hit,j,link⟩
  intro visit
  obtain ⟨p,low,j,link,slow⟩ := permanent margin visit
  exact ⟨p,j,link,Nat.add_lt_add_of_lt_of_le low (Nat.mul_le_mul_right _ slow)⟩

theorem floor_margin (high : 4478976 < n) (a : oddMoves n i≤305) (b : d≤305) :
    Margin n d i 479 305 :=
  ⟨through305,a,b,by omega,by omega⟩

private theorem odd_bound (n i : ℕ) :
    2*oddMoves n i + oddUpdate ((collatzStep^[i]) n) ≤ i+1 := by
  induction i with
  | zero => simp only [oddMoves,oddUpdate];split <;> omega
  | succ i ih =>
    rw [Function.iterate_succ_apply',oddMoves]
    have consecutive (x : ℕ) : oddUpdate x + oddUpdate (collatzStep x) ≤ 1 := by
      simp only [oddUpdate,collatzStep,Nat.even_iff]
      split_ifs <;> omega
    have := consecutive ((collatzStep^[i]) n)
    omega

theorem fixed610 (mark : n%12=5) (high : 4478976 < n) (price : d≤305) (time : i≤610)
    (k : ℕ) : By (target n d i k) d i ↔ By n d i := by
  have := odd_bound n i
  exact fixed mark (floor_margin high (by omega) price) k

theorem same_residue (mark : n%12=5) (high : 4478976 < n) (price : d≤305)
    (time : i≤610) (le : n≤y) (eq : n%period d i=y%period d i) :
    By n d i ↔ By y d i := by
  have dvd : stride n d i ∣ period d i :=
    Nat.mul_dvd_mul_right (pow_dvd_pow _ (show halves n i ≤ i from Nat.sub_le ..)) _
  have hit : period d i ∣ y-n := (Nat.modEq_iff_dvd' le).mp eq
  obtain ⟨k,h⟩ := dvd.trans hit
  rw [show y=target n d i k by unfold target;omega]
  exact (fixed610 mark high price time k).symm

theorem reads610 (price : d≤305) (time : i≤610) : Reads 4478976 d i (period d i) := by
  intro x y hx hy mx my same
  rcases le_total x y with le|le
  · exact same_residue mx hx price time le same
  exact (same_residue my hy price time le same.symm).symm

end CollatzMarks.VisitRay
