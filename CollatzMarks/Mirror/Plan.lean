import CollatzMarks.Mirror.Prefix

/-! A certificate of the family price. It records the shortest
halving clock, the budget that works, and the preceding comparison. -/
namespace CollatzMarks.Mirror
open Reverse
open private paid_seed from CollatzMarks.Mirror.Required
open private room from CollatzMarks.Mirror.Transfer

/-- At a rise r with d extra threes, s odd operations precede the
final r+d odd operations. The latter use h halvings. -/
structure Price (b : Bool) (r d s h : ℕ) : Prop where
  rise : 0<r
  cover : Covered r d
  paid : 0<s
  witness : ∃ a, Seed (r+d) h a
  shortest : ∀ a t, (minusStep^[t]) a=4 → count a t=r+d → r+d+h≤t
  fits : fee b*2^s*(2^h*4)<3^s*(2^r*3^d)
  stop : 2*(3^s*(2^r*3^d))≤3*(fee b*2^s*(2^h*4))

variable {b : Bool} {r d s h a : ℕ}

private theorem shift_price {k : ℕ} :
    (fee b*2^(k+d)*(2^h*4)<3^(k+d)*2^(r+d)) ↔
      fee b*2^k*(2^h*4)<3^k*(2^r*3^d) := by
  rw [pow_add 2 k,pow_add 3 k,pow_add 2 r]
  rw [show fee b*(2^k*2^d)*(2^h*4)=fee b*2^k*(2^h*4)*2^d by ring,
    show 3^k*3^d*(2^r*2^d)=3^k*(2^r*3^d)*2^d by ring]
  exact mul_lt_mul_iff_of_pos_right (Nat.two_pow_pos _)

theorem Price.qualifies (P : Price b r d s h) (root : Seed (r+d) h a) :
    Qualifies b (r+d) (s+d) a (r+d+h) := by
  obtain ⟨big,odd,hit,ct⟩ := root
  exact ⟨big,odd,hit,ct,by rw [Nat.add_sub_cancel_left,shift_price];exact P.fits⟩

theorem Price.small (P : Price b r d s h) (root : Seed (r+d) h a) :
    2^r*3^d*a≤2^h*4 := by
  have limit := paid_seed P.cover root.2.2.2 root.2.2.1
  rwa [Nat.add_sub_cancel_left] at limit

private theorem boundary {A C s : ℕ} (pos : 0<s)
    (no : ¬ A*2^(s-1)<3^(s-1)*C) : 2*(3^s*C)≤3*(A*2^s) := by
  obtain _|s := s
  · omega
  simp only [Nat.add_sub_cancel] at no
  calc
    _ = 6*(3^s*C) := by rw [pow_succ];ring
    _ ≤ 6*(A*2^s) := Nat.mul_le_mul_left _ (le_of_not_gt no)
    _ = _ := by rw [pow_succ];ring

/-- At every covered pair of depths the required finite data exist.
The price is the full odd count r+d+s, minimized over the family. -/
theorem price_exists (b : Bool) (pos : 0<r) (cover : Covered r d) :
    ∃ s h, Price b r d s h ∧ ∀ k, Retained b r d k ↔ r+d+s≤k := by
  obtain ⟨h,⟨a,root⟩,first⟩ := shortest_clock (by omega : 0<r+d)
  have law (i : ℕ) : Retained b r d (r+d+i) ↔
      0 < i+d ∧ fee b*2^i*(2^h*4)<3^i*(2^r*3^d) := by
    rw [retained_iff pos cover,show r+d+i-r=i+d by omega,
      first_clock (h:=h) (by omega) root.2.2.1 root.2.2.2 first,shift_price]
  obtain ⟨k,best⟩ := least_exists b (by omega : 0<r+d)
  obtain ⟨_,x,t,ok⟩ := required best.2.1
  have deep := room cover ok
  let s := k-(r+d)-d
  have large : 0<s := by unfold s;omega
  have cost (i : ℕ) : Retained b r d i ↔ r+d+s≤ i := by
    rw [transfer_price pos cover best]
    unfold s;omega
  have fits := ((law s).mp ((cost _).mpr le_rfl)).2
  refine ⟨s,h,⟨pos,cover,large,⟨a,root⟩,first,fits,?_⟩,cost⟩
  have no : ¬ fee b*2^(s-1)*(2^h*4)<3^(s-1)*(2^r*3^d) := by
    intro rate
    by_cases p : 0<s-1+d
    · have := (cost _).mp ((law _).mpr ⟨p,rate⟩)
      omega
    have zero : s-1=0 := by omega
    have small := paid_seed cover root.2.2.2 root.2.2.1
    rw [Nat.add_sub_cancel_left] at small
    rw [zero,pow_zero,pow_zero,mul_one,one_mul] at rate
    have fa : 1≤fee b := by cases b <;> decide
    exact rate.not_ge ((Nat.le_mul_of_pos_right _ (by have := root.1;omega : 0<a)).trans
      (small.trans (Nat.le_mul_of_pos_left _ fa)))
  have step := boundary (A:=fee b*(2^h*4)) (C:=2^r*3^d) large (by rwa [Nat.mul_right_comm])
  rwa [Nat.mul_right_comm (fee b)] at step

end CollatzMarks.Mirror
