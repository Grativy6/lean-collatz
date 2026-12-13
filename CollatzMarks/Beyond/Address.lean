import CollatzMarks.Beyond.Chain

/-! Two numbers have the same prescribed sequence of exact
single exits precisely when they share the corresponding low
binary digits. An extra bit specifies the final odd state. -/
namespace CollatzMarks.Beyond
open IntervalMap PairArrival Entrance ExitBudget Reverse
variable {x y k z r s h : ℕ} {rs : List ℕ}

theorem peel (a : Turn x r) (positive : 0<r) (live : 0<h) :
    y ≡ x [MOD 2^(r+(h+1))] ↔
      Turn y r ∧ halfway y r ≡ halfway x r [MOD 2^h] := by
  have step (n : ℕ) (t : Turn n r) : 2^r*(2*halfway n r+1)=3^r*(n+1) := by
    rw [←(exit_facts t positive).1]
    exact Mirror.row ⟨_,t.choose_spec.1⟩
  constructor
  · intro same
    obtain ⟨u,first,odd,eq⟩ := a
    have shift := same.add_right 1
    rw [first,pow_add 2 r] at shift
    have small := shift.of_dvd (dvd_mul_right (2^r) (2^(h+1)))
    have haveY : 2^r∣y+1 := Nat.modEq_zero_iff_dvd.mp
      (small.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)))
    obtain ⟨v,ini⟩ := haveY
    rw [ini] at shift
    have sameU := Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos r).ne' shift
    have close : v%4=u%4 := sameU.of_dvd (pow_dvd_pow 2 (by omega : 2≤h+1))
    have lhs := end_eq ini
    have rhs := end_eq first
    have last : 3^r*v%4=3^r*u%4 :=
      ((show v ≡ u [MOD 4] from close).mul_left (3^r))
    have t : Turn y r := ⟨v,ini,by omega,by omega⟩
    have both := (same.add_right 1).mul_left (3^r)
    rw [←step y t,←step x ⟨_,first,odd,eq⟩,pow_add 2 r] at both
    have sides := (Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos r).ne' both).add_right_cancel' 1
    rw [pow_succ'] at sides
    exact ⟨t,Nat.ModEq.mul_left_cancel' (by decide : 2≠0) sides⟩
  rintro ⟨t,same⟩
  have sides := ((same.mul_left' 2).add_right 1).mul_left' (2^r)
  rw [step y t,step x a,←pow_succ',←pow_add] at sides
  have unit := ((by decide : Nat.Coprime 2 3).pow_left (r+(h+1))).pow_right r
  exact (sides.cancel_left_of_coprime unit).add_right_cancel' 1

def Follows (x : ℕ) (rs : List ℕ) := ∃ z, Chain x rs z

theorem cylinder (chain : Chain x rs z) (y : ℕ) :
    Follows y rs ↔ y ≡ x [MOD 2^bits rs] := by
  induction chain generalizing y with
  | @nil x odd =>
    change Follows y [] ↔ y%2=x%2
    constructor
    · rintro ⟨_,g⟩;exact g.head.trans odd.symm
    intro same
    exact ⟨_,Chain.nil (same.trans odd)⟩
  | @step r x rs z live t tail ih =>
    have enough : 0<bits rs := by unfold bits;omega
    rw [show bits (r::rs)=r+(bits rs+1) by simp [bits];omega,peel t live enough,←ih]
    constructor
    · rintro ⟨_,g⟩
      cases g with
      | step _ a b => exact ⟨a,_,b⟩
    rintro ⟨a,_,b⟩
    exact ⟨_,Chain.step live a b⟩

end CollatzMarks.Beyond
