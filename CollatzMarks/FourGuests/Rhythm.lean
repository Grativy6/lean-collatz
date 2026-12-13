import CollatzMarks.FourGuests.Window

/-! On the two surviving phases, clocks and odd counts come
in lockstep. Each full turn adds five ticks and two odd updates. -/
namespace CollatzMarks.FourGuests
open Mirror MinusFive Reverse
variable {n k u v a p j w : ℕ}

private theorem five_more (start : w=5 ∨ w=7) (i : ℕ) :
    (minusStep^[i+5]) w=(minusStep^[i]) w ∧ count w (i+5)=2+count w i := by
  have loop : (minusStep^[5]) w=w := by rcases start with rfl|rfl <;> decide
  rw [Function.iterate_add_apply,loop]
  rcases start with rfl|rfl
  · change _ ∧ 1+(0+(1+(0+(0+count 5 i))))=_
    omega
  change _ ∧ 1+(0+(0+(1+(0+count 7 i))))=_
  omega

theorem rhythm (start : w=5 ∨ w=7) (hit : (minusStep^[j]) w=14) :
    ∃ s, (w=5 ∧ j=5*s+1 ∧ count w j=2*s+1) ∨
      (w=7 ∧ j=5*s+4 ∧ count w j=2*s+2) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases high : 5≤j
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le high
      rw [Nat.add_comm 5] at hit ⊢
      obtain ⟨go,fee⟩ := five_more start i
      rw [go] at hit
      obtain ⟨s,eq⟩ := ih i (by omega) hit
      exact ⟨s+1,by omega⟩
    refine ⟨0,?_⟩
    rcases start with rfl|rfl <;> interval_cases j <;> first | contradiction | decide

theorem from_five (s : ℕ) :
    (minusStep^[5*s+1]) 5=14 ∧ count 5 (5*s+1)=2*s+1 := by
  induction s with
  | zero => decide
  | succ s ih =>
    obtain ⟨go,pay⟩ := five_more (Or.inl rfl : 5=5 ∨ 5=7) (5*s+1)
    rw [show 5*(s+1)+1=5*s+1+5 by omega,go,pay,ih.1,ih.2]
    omega

theorem from_seven (s : ℕ) :
    (minusStep^[5*s+4]) 7=14 ∧ count 7 (5*s+4)=2*s+2 := by
  induction s with
  | zero => decide
  | succ s ih =>
    obtain ⟨go,pay⟩ := five_more (Or.inr rfl : 7=5 ∨ 7=7) (5*s+4)
    rw [show 5*(s+1)+4=5*s+4+5 by omega,go,pay,ih.1,ih.2]
    omega

theorem Row.shadow (c : Row n k u v) (hit : (collatzStep^[j]) p=16*v)
    (bill : oddMoves p j=a) (cap : a≤2*k) (size : p<n ∨ (a=2*k ∧ 2*p≤3*n)) :
    ∃ w, (w=5 ∨ w=7) ∧ (minusStep^[j]) w=14 ∧ count w j=a ∧ p+w=mult (2*k) j a*u := by
  have eq : (collatzStep^[j]) p+14=3^(oddMoves p j)*(2*(3^(2*k-a)*u)) := by
    rw [hit,bill,Nat.mul_left_comm _ 2,←Nat.mul_assoc (3^_),←pow_add,Nat.add_sub_of_le cap,←c.phase]
    omega
  obtain ⟨w,_,go,paid,rel⟩ := lift (by decide : 3≤14) (dvd_mul_right 2 _) eq
  rw [bill,←Nat.mul_assoc,←Nat.mul_assoc,←pow_succ] at rel
  rw [bill] at paid
  exact ⟨w,c.narrow go paid cap rel size,go,paid,rel⟩

end CollatzMarks.FourGuests
