import CollatzMarks.Beyond.Width

/-! At an unpaired halving the width b/m becomes (b/m−1)/2.
Only the first scale needs a separate check. -/
namespace CollatzMarks.Beyond
open Entrance Reverse Halving ExitBudget
variable {n k z y m b u d : ℕ}

theorem direct_half (even : k=2*z) (large : n≤z) (only : z%2=1 ∨ z%3=2) :
    Sender n z d ↔ Sender n k d := by
  subst k
  constructor
  · rintro ⟨p,pos,lt,hit⟩
    refine ⟨p,pos,lt,?_⟩
    by_contra no
    exact (blocks lt).mp (((blocks lt).mpr no).halve large only) hit
  rintro ⟨p,pos,lt,go⟩
  exact ⟨p,pos,lt,halve go⟩

def Local (z m u : ℕ) :=
  u<m ∨ (z%2=1 ∧ u<2*m) ∨ (z%2=1 ∧ z%3=1 ∧ u<4*m) ∨
    (z%2=0 ∧ z%3=2 ∧ u<3*m)

private theorem near (limits : Local z m u) (low : z≤y)
    (high : m*(y+1)≤m*(z+1)+u) (odd : y%2=1) (neq : y≠z) : 3∣y := by
  have h (l : ℕ) (e : u<l*m) : y<z+l := by
    have bound : m*(y+1)<m*(z+l+1) := by
      rw [show z+l+1=z+1+l by omega,Nat.mul_add m (z+1),Nat.mul_comm m l];omega
    have := Nat.lt_of_mul_lt_mul_left bound
    omega
  rcases limits with a|⟨o,a⟩|⟨o,t,a⟩|⟨o,t,a⟩
  · have := h 1 (by omega);omega
  · have := h 2 a;omega
  · have := h 4 a;omega
  have := h 3 a;omega

theorem Band.divide (ok : Band n k d m b) (even : k=2*z)
    (large : n≤z) (safe : ¬Sender n z d)
    (limits : Local z m u) (credit : m+2*u≤b) : Band n z d m u := by
  subst k
  refine ⟨ok.unit,large,?_⟩
  intro h y low high shape
  by_cases eq : y=z
  · rwa [eq]
  have odd := shape.resolve_right eq
  cases h with
  | zero =>
    rw [pow_zero,one_mul] at low high
    have div := near limits low high odd eq
    rintro ⟨p,_,lt,j,hit,_⟩
    exact no_start div (large.trans low) lt hit
  | succ h =>
    rw [pow_succ,Nat.mul_assoc] at low high
    have bound : 2*(m*(z+1)+u)≤m*(2*z+1)+b := by
      rw [show 2*(m*(z+1)+u)=m*(2*z+1)+(m+2*u) by ring]
      exact Nat.add_le_add_left credit _
    exact ok.block h y low (high.trans (Nat.mul_le_mul_left _ bound)) (.inl odd)

theorem Band.free (ok : Band n k d m b) (even : k=2*z)
    (large : n≤z) (only : z%2=1 ∨ z%3=2)
    (limits : Local z m u) (credit : m+2*u≤b) : Band n z d m u :=
  ok.divide even large ((direct_half even large only).not.mpr ok.here) limits credit

end CollatzMarks.Beyond
