import CollatzMarks.Mirror.Required
import CollatzMarks.Mirror.Uniform

/-! Even allowing arbitrary halving patterns and arbitrary positive starts,
the least odd cost of a fresh meeting eventually exceeds twice the rise
by more than any fixed additive allowance. -/
namespace CollatzMarks.Mirror
open Reverse Finset

/-- At most twice the rise plus a fixed allowance. -/
def Affordable (m r : ℕ) := Possible false r (r+m)

/-- A fixed allowance forces a bounded mirror seed. No bound on halving
counts, or on the point of the first meeting, enters this conclusion. -/
theorem bounded_seed {m r : ℕ} (ok : Affordable m r) :
    ∃ a t, 3≤a ∧ a%2=1 ∧ (minusStep^[t]) a=4 ∧ count a t=r ∧ 2^m*a<2^112*3^m := by
  obtain ⟨_,a,t,big,par,hit,cnt,rate⟩ := required ok
  refine ⟨a,t,big,par,hit,cnt,?_⟩
  have limit := uniform_distortion hit
  rw [cnt] at limit
  rw [show fee false=1 by rfl,one_mul,pow_add,pow_add] at rate
  have short : 2^m*(2^(t-r)*4)<3^r*3^m := by
    rw [Nat.mul_assoc,Nat.mul_comm _ (2^r)] at rate
    exact Nat.lt_of_mul_lt_mul_left rate
  apply Nat.lt_of_mul_lt_mul_left (a:=3^r)
  calc
    _ = 2^m*(3^r*a) := by ring
    _ ≤ 2^m*(2^112*(2^(t-r)*4)) := Nat.mul_le_mul_left _ limit
    _ = 2^112*(2^m*(2^(t-r)*4)) := by ring
    _ < 2^112*(3^r*3^m) := Nat.mul_lt_mul_of_pos_left short (by positivity)
    _ = _ := by ring

/-- Once the mirror visits 4 it runs to 2 and 1. In particular the
single seed records at most one possible rise length. -/
theorem four_unique {a i j : ℕ} (hi : (minusStep^[i]) a=4)
    (hj : (minusStep^[j]) a=4) : i=j := by
  have first {s t : ℕ} (short : s<t)
      (hs : (minusStep^[s]) a=4) (ht : (minusStep^[t]) a=4) : False := by
    apply no_loop (a:=4) (t:=0) rfl (Nat.sub_pos_of_lt short)
    rw [←hs,←Function.iterate_add_apply,Nat.sub_add_cancel short.le,ht,hs]
  exact le_antisymm (le_of_not_gt fun lt => first lt hj hi)
    (le_of_not_gt fun lt => first lt hi hj)

/-- An upper bound on the number of exceptional rises. It is not
a bound on their positions. The path to 4 need not be decidable here. -/
theorem finite_affordable (m : ℕ) :
    ∃ s : Finset ℕ, s.card ≤ 2^111*3^m/2^m ∧ ∀ r, r∈s ↔ Affordable m r := by
  classical
  let depth (a : ℕ) := if h : ∃ t, (minusStep^[t]) a=4 then count a (Nat.find h) else 0
  let pool := (range (2^111*3^m/2^m)).image fun i => depth (2*i+3)
  refine ⟨pool.filter (Affordable m),
    (card_filter_le ..).trans (card_image_le.trans (card_range _).le),?_⟩
  intro r
  rw [mem_filter]
  refine ⟨fun h => h.2,fun ok => ⟨?_,ok⟩⟩
  obtain ⟨a,t,big,odd,hit,cnt,small⟩ := bounded_seed ok
  obtain ⟨i,code⟩ : ∃ i, a=2*i+3 := ⟨a/2-1,by omega⟩
  apply mem_image.mpr
  refine ⟨i,mem_range.mpr ?_,?_⟩
  · apply Nat.le_div_iff_mul_le (Nat.two_pow_pos m) |>.mpr
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    calc
      _ = 2^m*(2*(i+1)) := by rw [Nat.succ_eq_add_one];ring
      _ ≤ 2^m*a := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := small.le
      _ = 2*(2^111*3^m) := by ring
  · have exists_hit : ∃ t, (minusStep^[t]) a=4 := ⟨t,hit⟩
    rw [←code,show depth a=count a (Nat.find exists_hit) from dif_pos exists_hit,
      four_unique (Nat.find_spec exists_hit) hit,cnt]

/-- The lower margin above slope two tends to infinity, uniformly in
the two starts. This is an existence theorem for the threshold. -/
theorem unbounded_margin (m : ℕ) :
    ∃ R, ∀ (r : ℕ), R≤r → ∀ w p j, p<w → 2^r∣w+1 →
      fresh w p (2*r-1) j → 2*r+m<oddMoves p j := by
  obtain ⟨s,_,exact_set⟩ := finite_affordable m
  obtain ⟨b,hb⟩ := s.finite_toSet.bddAbove
  refine ⟨b+1,?_⟩
  intro r large w p j small long first
  by_contra! cheap
  have := hb ((exact_set r).mpr ⟨by omega,w,p,j,small,by simp,long,first,by omega⟩)
  omega

/-- The same bound applies after any number of ordinary steps,
provided the original has reached at least the starting height. -/
theorem delayed_margin (m : ℕ) :
    ∃ R, ∀ (r : ℕ), R≤r → ∀ n p i j, p<n → n≤(collatzStep^[i]) n →
      2^r∣(collatzStep^[i]) n+1 →
      fresh n p (i+(2*r-1)) j → 2*r+m<oddMoves p j := by
  obtain ⟨R,price⟩ := unbounded_margin m
  refine ⟨R,?_⟩
  intro r large n p i j small high long first
  apply price r large _ p j (lt_of_lt_of_le small high) long
  constructor
  · rw [←Function.iterate_add_apply,Nat.add_comm]
    exact first.1
  · intro b lt c le
    rw [←Function.iterate_add_apply]
    exact first.2 _ (by omega) c le

end CollatzMarks.Mirror
