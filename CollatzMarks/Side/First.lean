import CollatzMarks.Side.Fall

/-! A single odd update at the fifth halving supplies the first
eligible checkpoint exactly through ten rises. At eleven this
particular visitor becomes larger than the original. -/
namespace CollatzMarks.Side
open Entrance Reverse Thin
variable {k t p h r : ℕ}

def early (t : ℕ) := (128*base 3 t-1)/3
def guest (r t : ℕ) := (8*base r t-1)/3

theorem unmarked (s : selected 3 k t) :
    early t<home t ∧ early t%12=1 ∧
      (collatzStep^[27]) (home t)=collatzStep (early t) := by
  have bal := height (run s)
  obtain ⟨cap,rem⟩ := top le_rfl s
  rw [cap] at bal
  unfold turn at bal
  have eq : (collatzStep^[27]) (home t)=128*base 3 t :=
    (halved le_rfl s 1 128 (by decide)).1
  rw [eq,collatzStep,if_neg (by rw [Nat.even_iff];unfold early;omega)]
  unfold early home;omega

theorem candidate (long : 3≤r) (s : selected r k t) :
    guest r t%12=5 ∧ (collatzStep^[20+2*r+5]) (home t)=collatzStep (guest r t) := by
  have rem := (top long s).2
  rw [(halved long s 5 8 (by decide)).1,collatzStep,
    if_neg (by rw [Nat.even_iff];unfold guest;omega)]
  unfold guest;omega

theorem scales (long : 3≤r) (s : selected r k t) : guest r t<home t ↔ r≤10 := by
  have bal := height (run s)
  rw [(top long s).1] at bal
  unfold turn at bal
  unfold guest home
  by_cases mid : r≤10
  · have le : 3^r≤58*2^r := (by decide +kernel : ∀ i≤10, 3^i≤58*2^i) r mid
    have prod := Nat.mul_le_mul_right (1366328+14348907*t+1) le
    rw [←bal,Nat.mul_comm 58,Nat.mul_assoc] at prod
    have := Nat.le_of_mul_le_mul_left prod (Nat.two_pow_pos _)
    omega
  have big : 64*2^r≤3^r := by
    have le : 11≤r := by omega
    clear * - le
    induction r,le using Nat.le_induction with
    | base => decide
    | succ r _ ih => rw [pow_succ,pow_succ];omega
  have prod := Nat.mul_le_mul_right (1366328+14348907*t+1) big
  rw [←bal,Nat.mul_comm 64,Nat.mul_assoc] at prod
  have := Nat.le_of_mul_le_mul_left prod (Nat.two_pow_pos _)
  omega

theorem first (long : 3≤r) (within : r≤10) (s : selected r k t) :
    (∃ p<home t, p%12=5 ∧ Seen p (home t) (6+k) h) ↔ 20+2*r+5≤h := by
  constructor
  · rintro ⟨p,sm,mark,yes⟩
    by_contra! early
    exact missed long s sm mark (yes.extend (by omega))
  intro le
  obtain ⟨mark,eq⟩ := candidate long s
  refine ⟨guest r t,(scales long s).mpr within,mark,_,le,1,eq.symm,?_⟩
  rw [(halved long s 5 8 (by decide)).2]
  have odd : oddMoves (guest r t) 1≤1 := by
    simp [oddMoves,oddUpdate,show guest r t%2≠0 by omega]
  omega

end CollatzMarks.Side
