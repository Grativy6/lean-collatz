import CollatzMarks.FourGuests.Rhythm

/-! Moving one turn back scales the displaced start by 9/8.
Only three choices on the five phase can still fit below n.
On the seven phase only the last turn fits. -/
namespace CollatzMarks.FourGuests
open Mirror MinusFive Reverse
variable {n k u v a p j b : ℕ}

def Route (n k p j a : ℕ) :=
  (∃ b≤2, 2^(3*b+2)*(p+5)=3^(2*b+1)*(n+5) ∧ j+5*b+4=5*k ∧ a+2*b+1=2*k) ∨
    (p+2=n ∧ j+1=5*k ∧ a=2*k)

private theorem high_five (late : 3≤b) : 2^(3*b+2)≤3^(2*b+1) := by
  induction b,late using Nat.le_induction with
  | base => decide
  | succ b _ ih =>
    rw [show 3*(b+1)+2=3*b+2+3 by omega,show 2*(b+1)+1=2*b+1+2 by omega,
      pow_add 2,pow_add 3]
    exact Nat.mul_le_mul ih (by decide)

private theorem high_seven (late : 1≤b) : 9*2^(3*b)≤8*3^(2*b) := by
  induction b,late using Nat.le_induction with
  | base => decide
  | succ b _ ih =>
    rw [show 3*(b+1)=3*b+3 by omega,show 2*(b+1)=2*b+2 by omega,
      pow_add 2,pow_add 3,←Nat.mul_assoc,←Nat.mul_assoc 8]
    exact Nat.mul_le_mul ih (by decide)

theorem Row.routes (c : Row n k u v) (hit : (collatzStep^[j]) p=16*v)
    (bill : oddMoves p j=a) (cap : a≤2*k) (size : p<n ∨ (a=2*k ∧ 2*p≤3*n)) :
    Route n k p j a := by
  obtain ⟨w,start,go,paid,eq⟩ := c.shadow hit bill cap size
  obtain ⟨s,⟨rfl,len,cost⟩|⟨rfl,len,cost⟩⟩ := rhythm start go
  · let b := k-s-1
    have count : a+2*b+1=2*k := by unfold b;omega
    have ticks : j+5*b+4=5*k := by unfold b;omega
    have rel : 2^(3*b+2)*(p+5)=3^(2*b+1)*(n+5) := by
      rw [eq,mult,show 2*k-a=2*b+1 by omega,←Nat.mul_assoc,←Nat.mul_assoc,←pow_add,
        show 3*b+2+(j-a+1)=3*k by omega,c.source]
      ring
    refine .inl ⟨b,?_,rel,ticks,count⟩
    by_contra! large
    have ht := Nat.mul_le_mul_right (n+5) (high_five large)
    rw [←rel] at ht
    have := Nat.le_of_mul_le_mul_left ht (Nat.two_pow_pos _)
    omega
  let b := k-s-1
  have count : a+2*b=2*k := by unfold b;omega
  have ticks : j+5*b+1=5*k := by unfold b;omega
  have rel : 2^(3*b)*(p+7)=3^(2*b)*(n+5) := by
    rw [eq,mult,show 2*k-a=2*b by omega,←Nat.mul_assoc,←Nat.mul_assoc,←pow_add,
      show 3*b+(j-a+1)=3*k by omega,c.source]
    ring
  have zero : b=0 := by
    by_contra! pos
    have h := Nat.mul_le_mul_right (n+5) (high_seven (by omega : 1≤b))
    rw [Nat.mul_assoc,Nat.mul_assoc 8,←rel,Nat.mul_left_comm,Nat.mul_left_comm 8] at h
    have := Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos _)
    have := c.large.1
    omega
  rw [zero] at rel
  norm_num at rel
  exact .inr (by omega)

end CollatzMarks.FourGuests
