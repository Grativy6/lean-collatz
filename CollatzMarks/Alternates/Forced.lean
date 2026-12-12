import CollatzMarks.Alternates.Tight

/-! The two sharp odd budgets force the duration of the last
32 odd updates. They also force all initial halving choices. -/
namespace CollatzMarks.Alternates
open Reverse Mirror
open private budget_growth weight_le from CollatzMarks.MovingWindow

def original (q : ℕ) := 275607850087+293534171136*q
def target (q : ℕ) := 6959420205741716+4*3^32*q

private theorem final_segment {q t x : ℕ}
    (visit : (collatzStep^[t]) x=target q) (ct : oddMoves x t=32)
    (upper : x<28000000*original q) :
    t=92 ∧ 14000000*original q≤x := by
  have m : target q ≡ 6959420205741716 [MOD 2*3^32] := by
    rw [target]
    have h : 2*3^32 ∣ 4*3^32*q := by exact ⟨2*q,by ring⟩
    simpa only [Nat.add_zero] using
      (Nat.modEq_zero_iff_dvd.mpr h).add_left 6959420205741716
  have lo : 92≤t := by
    by_contra! h
    have a := passes (show t≤91 by omega) ct (show (collatzStep^[t]) x ≡ 6959420205741716 [MOD 2*3^32] by rw [visit];exact m)
    rw [screened_blocked] at a
    contradiction
  have hi : t≤92 := early visit ct (by norm_num [target,original] at upper ⊢;omega)
  refine ⟨le_antisymm hi lo,?_⟩
  exact costly visit ct m screened_blocked (by norm_num [original,target];omega)

private theorem initial_segment {q x t k : ℕ} (low : x<original q)
    (exp : (collatzStep^[t]) x%2=1) (ct : oddMoves x t=k)
    (budget : k=41 ∨ k=42) : (collatzStep^[t]) x < 28000000*original q := by
  have h := budget_growth ct.le
  rw [weight,if_neg (by omega : ¬(collatzStep^[t]) x%2=0)] at h
  have := weight_le x
  rcases budget with rfl|rfl <;> norm_num [original] at low h ⊢ <;> omega

private theorem forced {q p x j k : ℕ} (small : p<original q) (odd : x%2=1)
    (visit : (collatzStep^[j]) p=x) (ct : oddMoves p j=k)
    (budget : k=41 ∨ k=42) (floor : 14000000*original q≤x) :
    j=2*k ∧ 2^k*(x+1)=3^k*(p+1) := by
  have lo := spacing_end (by rw [visit];exact odd) ct
  have hi : j≤2*k := by
    apply early visit ct
    rcases budget with rfl|rfl <;> norm_num [original] at small floor ⊢ <;> omega
  have t := hi.antisymm lo
  subst j
  exact ⟨rfl,tight odd visit ct⟩

/-- Before the last 32 odd moves, the unmarked route has exactly
41 single halves. The marked route has 42 after its opening two-cut. -/
theorem split_route {q p t k : ℕ} (small : p<original q)
    (hit : (collatzStep^[t]) p=target q) (count : oddMoves p t=k+32)
    (budget : k=41 ∨ k=42) :
    t=2*k+92 ∧ ∃ x, (collatzStep^[92]) x=target q ∧
      oddMoves x 92=32 ∧ 2^k*(x+1)=3^k*(p+1) := by
  obtain ⟨j,b,eq,odd,ct⟩ := odd_suffix (by decide : 0<32) (by omega : 32≤oddMoves p t)
  rw [eq,Nat.add_comm,Function.iterate_add_apply] at hit
  rw [eq,oddMoves_add,ct] at count
  have pay : oddMoves p j=k := by omega
  obtain ⟨rfl,ge⟩ := final_segment hit ct (initial_segment small odd pay budget)
  obtain ⟨rfl,slope⟩ := forced small odd rfl pay budget ge
  exact ⟨eq,_,hit,ct,slope⟩

end CollatzMarks.Alternates
