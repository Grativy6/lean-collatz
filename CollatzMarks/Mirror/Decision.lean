import CollatzMarks.Mirror.Premium

/-! One finite mirror computation decides both directions of a price
comparison. The time limit and the seed interval use integer inequalities. -/
namespace CollatzMarks.Mirror
open Reverse
open private small from CollatzMarks.Mirror.Product

private theorem strip {r a t : ℕ} (pos : 0<r) (hit : (minusStep^[t]) a=4)
    (cnt : count a t=r) :
    ∃ b j, 3≤b ∧ b%2=1 ∧ (minusStep^[j]) b=4 ∧ count b j=r ∧ j≤t := by
  induction t generalizing a with
  | zero => rw [count] at cnt;omega
  | succ t ih =>
    by_cases even : a%2=0
    · rw [Function.iterate_succ_apply] at hit
      rw [count,oddUpdate,if_pos even,zero_add] at cnt
      obtain ⟨b,j,big,odd,go,ct,le⟩ := ih hit cnt
      exact ⟨b,j,big,odd,go,ct,by omega⟩
    have big : 3≤a := by
      by_contra! h
      have := small a (by omega) (t+1)
      omega
    exact ⟨a,t+1,big,by omega,hit,cnt,le_rfl⟩

/-- h is the greatest number of halvings compatible with the fee.
n is any sufficiently large seed cutoff, with a checkable sixth-power test. -/
theorem decision {marked : Bool} {r s h n : ℕ} (hr : 0<r) (hs : 0<s)
    (yes : fee marked*2^s*(2^h*4)<3^s*2^r)
    (no : 3^s*2^r≤fee marked*2^s*(2^(h+1)*4))
    (wide : (2*r+1)*(2^h*4)^6 < (3^r*(n+1))^6) :
    Possible marked r s ↔ noMirror r h n=false := by
  rw [←Bool.not_eq_true, noMirror_complete wide]
  constructor
  · intro ok exclude
    obtain ⟨_,a,t,_,_,go,cnt,cheap⟩ := required ok
    have late : h+1 ≤ t-r := by have := exclude a t go cnt;omega
    exact cheap.not_ge (no.trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) late))))
  · intro ok
    push Not at ok
    obtain ⟨a,t,hit,cnt,le⟩ := ok
    obtain ⟨b,j,big,odd,go,ct,lim⟩ := strip hr hit cnt
    refine (price_iff ..).mpr ⟨hr,hs,b,j,big,odd,go,ct,?_⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : j-r≤h)))) yes

/-- Use the shortest mirror path once for all partner types and budgets. -/
theorem first_clock {r h a : ℕ} (hr : 0<r)
    (done : (minusStep^[r+h]) a=4) (ct : count a (r+h)=r)
    (earliest : ∀ b t, (minusStep^[t]) b=4 → count b t=r → r+h≤t)
    (marked : Bool) (s : ℕ) :
    Possible marked r s ↔ 0<s ∧ fee marked*2^s*(2^h*4)<3^s*2^r := by
  constructor
  · intro ok
    obtain ⟨pos,b,t,_,_,hit,cnt,rate⟩ := required ok
    have le : h≤t-r := by have := earliest b t hit cnt;omega
    exact ⟨pos,lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le))) rate⟩
  rintro ⟨pos,rate⟩
  obtain ⟨b,j,big,odd,hit,cnt,le⟩ := strip hr done ct
  have time := le.antisymm (earliest b j hit cnt)
  refine (price_iff ..).mpr ⟨hr,pos,b,j,big,odd,hit,cnt,?_⟩
  rw [time,Nat.add_sub_cancel_left]
  exact rate

def Seed (R h a : ℕ) : Prop :=
  3≤a ∧ a%2=1 ∧ (minusStep^[R+h]) a=4 ∧ count a (R+h)=R

/-- The first hit for an odd count R can always start at an odd seed. -/
theorem shortest_clock {R : ℕ} (hr : 0<R) :
    ∃ h, (∃ a, Seed R h a) ∧ ∀ a t, (minusStep^[t]) a=4 → count a t=R → R+h≤t := by
  classical
  have any : ∃ t a, (minusStep^[t]) a=4 ∧ count a t=R := by
    obtain ⟨k,least⟩ := least_exists false hr
    obtain ⟨_,a,t,_,_,hit,cnt,_⟩ := required least.2.1
    exact ⟨t,a,hit,cnt⟩
  obtain ⟨a,hit,cnt⟩ := Nat.find_spec any
  have enough := cnt.symm.le.trans (count_le _ _)
  have duration := Nat.add_sub_of_le enough
  obtain ⟨v,j,large,odd,go,bill,le⟩ := strip hr hit cnt
  have same := le.antisymm (Nat.find_min' any ⟨v,go,bill⟩)
  refine ⟨Nat.find any-R,⟨v,large,odd,?_,?_⟩,?_⟩
  · rwa [duration,←same]
  · rwa [duration,←same]
  intro x t visit price
  rw [duration]
  exact Nat.find_min' any ⟨x,visit,price⟩

/-- The clock exists for every r, independently of the partner rule.
A finite search can stop at the first mirror hit with r odd moves. -/
theorem shared_clock {r : ℕ} (hr : 0<r) :
    ∃ h, ∀ marked s, Possible marked r s ↔
      0<s ∧ fee marked*2^s*(2^h*4)<3^s*2^r := by
  obtain ⟨h,⟨a,root⟩,early⟩ := shortest_clock hr
  exact ⟨h,first_clock hr root.2.2.1 root.2.2.2 early⟩

end CollatzMarks.Mirror
