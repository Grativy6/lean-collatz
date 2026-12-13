import CollatzMarks.Beyond.Realize

/-! A repeatable four-rung climb followed by a one-rung climb.
The affine constant 227 disappears under the change of variable
n ↦ 115n+227. Every block spends seven binary digits. -/
namespace CollatzMarks.Beyond
open IntervalMap PairArrival Entrance ExitBudget Reverse
variable {n z t d : ℕ}

def pairs : ℕ → List ℕ
  | 0 => []
  | t+1 => 4::1::pairs t

def code (n : ℕ) := 115*n+227

theorem pairs_paid (t : ℕ) : Paid (pairs t) := by
  induction t with
  | zero => exact Paid.nil
  | succ _ ih => exact Paid.pair le_rfl (by decide) ih

theorem lengths (t : ℕ) :
    (pairs t).sum=5*t ∧ ticks (pairs t)=12*t ∧ bits (pairs t)=7*t+1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    simp only [ticks,bits,pairs,List.sum_cons,List.length_cons] at ih ⊢
    omega

private theorem cancel {u v x y p q : ℕ} (src : n+1=16*u) (left : p=2*x)
    (top : p+1=81*u) (mid : x+1=2*v) (right : q=2*y) (other : q+1=3*v) :
    128*code y=243*code n := by
  have first : 32*x=81*n+65 := by rw [left] at top;clear * - top src;omega
  have next : 4*y=3*x+1 := by rw [right] at other;clear * - other mid;omega
  have eq : 128*y=243*n+227 := by
    rw [show 128*y=3*(32*x)+32 by rw [show 128*y=32*(4*y) by ring,next];ring,first]
    ring
  unfold code
  rw [Nat.mul_add 128,Nat.mul_left_comm 128 115,eq]
  ring

theorem block (a : Turn n 4) (b : Turn (halfway n 4) 1) :
    128*code (halfway (halfway n 4) 1)=243*code n := by
  have left := (exit_facts a (by decide)).1
  have right := (exit_facts b (by decide)).1
  obtain ⟨u,src,_⟩ := a
  obtain ⟨v,mid,_⟩ := b
  exact cancel src left (end_eq src) mid right (end_eq mid)

theorem scale (chain : Chain n (pairs t) z) : 2^(7*t)*code z=243^t*code n := by
  induction t generalizing n with
  | zero =>
    rw [pairs] at chain
    cases chain;simp
  | succ t ih =>
    rw [pairs] at chain
    cases chain with
    | step _ a rest =>
      cases rest with
      | step _ b tail =>
        rw [Nat.mul_succ,pow_add,show (2:ℕ)^7=128 by decide,
          Nat.mul_right_comm,ih tail,Nat.mul_assoc,Nat.mul_comm _ 128,block a b,pow_succ 243,Nat.mul_assoc]

theorem chain_div (chain : Chain n (pairs t) z) : 2^(7*t+1)∣code n := by
  have endOdd (x rs y) (h : Chain x rs y) : y%2=1 := by
    induction h with
    | nil odd => exact odd
    | step _ _ _ ih => exact ih
  have even : 2∣code z := by have := endOdd _ _ _ chain;unfold code;omega
  have prime := ((by decide : Nat.Coprime 2 243).pow_left (7*t+1)).pow_right t
  apply prime.dvd_of_dvd_mul_left
  rw [←scale chain,pow_succ]
  exact Nat.mul_dvd_mul_left _ even

theorem recognize : Follows n (pairs t) ↔ 2^(7*t+1)∣code n := by
  constructor
  · rintro ⟨z,chain⟩;exact chain_div chain
  intro tag
  obtain ⟨x,z,chain⟩ := construct (pairs_paid t).live
  rw [cylinder chain,(lengths t).2.2]
  have eq : code n ≡ code x [MOD 2^(7*t+1)] :=
    (Nat.modEq_zero_iff_dvd.mpr tag).trans (Nat.modEq_zero_iff_dvd.mpr (chain_div chain)).symm
  exact (eq.add_right_cancel' 227).cancel_left_of_coprime
    ((by decide : Nat.Coprime 2 115).pow_left _)

theorem deadline (tag : n%3^d≤1) (passes : 2^(7*t+1)∣code n) :
    Clear n d (12*t) ∧ oddMoves n (12*t)=5*t ∧
    2^(7*t)*code ((collatzStep^[12*t]) n)=243^t*code n := by
  obtain ⟨z,chain⟩ := recognize.mpr passes
  obtain ⟨go,cost⟩ := chain.run
  have shield := guarded (pairs_paid t) chain tag
  obtain ⟨bill,clock,_⟩ := lengths t
  rw [clock,bill] at cost
  rw [clock] at go shield
  exact ⟨shield,cost,by rw [go];exact scale chain⟩

theorem finite (passes : 2^(7*t+1)∣code n) : 7*t+1≤(code n).log2 :=
  (Nat.le_log2 (by unfold code;omega : code n≠0)).mpr
    (Nat.le_of_dvd (by unfold code;omega) passes)

end CollatzMarks.Beyond
