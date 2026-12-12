import CollatzMarks.FirstCheckpoint.Positive
import CollatzMarks.Rewind

/-! Two possible starting checkpoints for the same 37-step suffix.
The second path pays one less step. Its starting point can be too large. -/
namespace CollatzMarks.NextCheckpoint
open FirstCheckpoint

def entry (t : ℕ) := origin (2187*t+976)
def left (b : ℕ) := (4*b-5)/3
def right (b : ℕ) := 4*b-3

variable {b t r u : ℕ}

theorem anchor (t : ℕ) :
    parent37 t<entry t ∧ 27*(entry t+3)<32*(parent37 t+1) :=
  ⟨(at_one t).1,by norm_num [entry,origin,parent37];omega⟩

theorem left_label (digit : b%3=2) :
    left b%12=5 ↔ b%9=5 := by unfold left;omega

theorem right_label (digit : b%3=2) : right b%12=5 := by unfold right;omega

theorem relation (digit : b%3=2) : right b=3*left b+2 := by unfold left right;omega

/-- The two paths have joined after clocks four and three. -/
theorem join (digit : b%3=2) (par : b%2=0) :
    (collatzStep^[4]) (left b)=(collatzStep^[3]) (right b) := by
  have three : (collatzStep^[3]) (left b)=b-1 := by
    obtain ⟨a,eq⟩ : ∃ a, b=3*a+2 := ⟨b/3,by omega⟩
    rw [show left b=4*a+1 by unfold left;omega,three_steps_four_one];omega
  rw [show 4=3+1 by decide,Function.iterate_succ_apply',three,
    show right b=4*(b-1)+1 by unfold right;omega,three_steps_four_one,
    collatzStep,if_neg (by rw [Nat.even_iff];omega)]

theorem walk_left (charge : parent37 t+1=3^r*u) (size : b=2^r*u)
    (digit : b%3=2) :
    (collatzStep^[2*r+3]) (left b)=parent37 t := by
  have enter : (collatzStep^[3]) (left b)=b-1 := by
    obtain ⟨a,eq⟩ : ∃ a, b=3*a+2 := ⟨b/3,by omega⟩
    rw [show left b=4*a+1 by unfold left;omega,three_steps_four_one];omega
  rw [Function.iterate_add_apply,enter]
  apply Rewind.through_odds
  rw [Nat.sub_add_cancel (by omega : 1≤b),size,charge,Nat.mul_left_comm]

theorem walk_right (pos : 0<r) (charge : parent37 t+1=3^r*u) (size : b=2^r*u)
    (digit : b%3=2) :
    (collatzStep^[2*r+2]) (right b)=parent37 t := by
  have even : b%2=0 := Nat.mod_eq_zero_of_dvd
    ((dvd_pow_self 2 pos.ne').trans ⟨_,size⟩)
  have go := walk_left charge size digit
  rw [show 2*r+3=(2*r-1)+4 by omega,Function.iterate_add_apply,join digit even,
    ←Function.iterate_add_apply,show 2*r-1+3=2*r+2 by omega] at go
  exact go

theorem left_smaller (pos : 0<r) (charge : parent37 t+1=3^r*u)
    (size : b=2^r*u) : left b<parent37 t := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [pow_succ',Nat.mul_assoc] at size charge
  have h := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 2≤3) a)
  have live : 0<parent37 t := by unfold parent37;omega
  unfold left
  omega

/-- Exact threshold with respect to the original start, allowing
the high digits of the parameter to be arbitrary. -/
theorem right_smaller (charge : parent37 t+1=3^r*u) (size : b=2^r*u) :
    right b<entry t ↔ 4≤r := by
  obtain ⟨close,lower⟩ := anchor t
  constructor
  · intro small
    by_contra! few
    have cmp : 32*3^r≤27*(4*2^r) := by interval_cases r <;> decide
    have scale := Nat.mul_le_mul_right u cmp
    rw [Nat.mul_assoc 32,Nat.mul_assoc 27,Nat.mul_assoc 4,←size,←charge] at scale
    unfold right at small
    omega
  intro big
  have cmp : 4*2^r≤3^r := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le big
    rw [pow_add,pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have scale := Nat.mul_le_mul_right u cmp
  rw [Nat.mul_assoc,←size,←charge] at scale
  unfold right;omega

theorem use_left (pos : 0<r) (charge : parent37 t+1=3^r*u) (size : b=2^r*u)
    (digit : b%9=5) : FiveHit (entry t) 1 (40+2*r) := by
  have ok : b%3=2 := by omega
  refine ⟨_,(left_smaller pos charge size).trans (anchor t).1,
    (left_label ok).mpr digit,1,le_rfl,_,le_rfl,?_⟩
  rw [show 40+2*r=37+(2*r+3) by omega,Function.iterate_add_apply,
    walk_left charge size ok]
  exact (at_one t).2

theorem use_right (big : 4≤r) (charge : parent37 t+1=3^r*u) (size : b=2^r*u)
    (digit : b%3=2) : FiveHit (entry t) 1 (39+2*r) := by
  refine ⟨_,(right_smaller charge size).mpr big,right_label digit,1,le_rfl,_,le_rfl,?_⟩
  rw [show 39+2*r=37+(2*r+2) by omega,Function.iterate_add_apply,
    walk_right (by omega) charge size digit]
  exact (at_one t).2

end CollatzMarks.NextCheckpoint
