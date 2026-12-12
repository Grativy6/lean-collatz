import CollatzMarks.LongReturn.Attach
import CollatzMarks.LongReturn.Rate
import CollatzMarks.Mirror.Rising

/-! A cost comparison before the new path enters the old one.
The strict comparison uses the original start as the floor. -/
namespace CollatzMarks.LongReturn
open Mirror

theorem Route.shifted {x y k a : ℕ} (w : Route x y k a) (t : ℕ) :
    Route (x+3^k*t) (y+2^a*t) k a := by
  refine ⟨lt_of_lt_of_le w.positive (Nat.le_add_right ..),?_,?_⟩
  · calc
      _ = 3^k*(y+1)+3^k*2^a*t := by ring
      _ ≤ 2^a*(x+1)+3^k*2^a*t := Nat.add_le_add w.size le_rfl
      _ = _ := by ring
  intro u
  rw [Nat.add_assoc y,←Nat.mul_add,Nat.add_assoc x,←Nat.mul_add]
  exact w.run (t+u)

/-- The two route sizes combine before the individual parameters
are chosen. This avoids any comparison of rounded real logarithms. -/
theorem reduced_size {r a h z p y : ℕ} (line : Route (4*y) z (r+16) a)
    (left : 3^(h+1)*(p+1) < 4*2^h*(z+1)) :
    3^r*3^(17+h)*(p+1) < 16*2^(a+h)*(y+1) := by
  calc
    _ = 3^(r+16)*(3^(h+1)*(p+1)) := by
      rw [←pow_add,←Nat.mul_assoc,←pow_add,show r+(17+h)=r+16+(h+1) by omega]
    _ < 3^(r+16)*(4*2^h*(z+1)) := Nat.mul_lt_mul_of_pos_left left (by positivity)
    _ = 4*2^h*(3^(r+16)*(z+1)) := by ring
    _ ≤ 4*2^h*(2^a*(4*y+1)) := Nat.mul_le_mul_left _ line.size
    _ ≤ 4*2^h*(2^a*(4*(y+1))) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      omega
    _ = _ := by rw [pow_add];ring

theorem cheaper {v r a p y : ℕ} (pos : 0<r) (paid : 2*a≤5*(r+16)+3)
    (rise : 2^r*(y+1)≤3^r*(raised v+1))
    (size : 3^r*3^(17+prefixLen r)*(p+1) < 16*2^(a+prefixLen r)*(y+1)) :
    p<start v := by
  let h := prefixLen r
  have cmp : 80*(raised v+1) ≤ 513*start v := by unfold raised start;omega
  have rate := (budgets pos paid).1
  have lt : (3^r*(5*3^(17+h)*2^r))*(p+1) < (3^r*(5*3^(17+h)*2^r))*start v := by
    calc
      _ = (5*2^r)*(3^r*3^(17+h)*(p+1)) := by ring
      _ < (5*2^r)*(16*2^(a+h)*(y+1)) := Nat.mul_lt_mul_of_pos_left size (by positivity)
      _ = 5*16*2^(a+h)*(2^r*(y+1)) := by ring
      _ ≤ 5*16*2^(a+h)*(3^r*(raised v+1)) := Nat.mul_le_mul_left _ rise
      _ = 3^r*2^(a+h)*(80*(raised v+1)) := by ring
      _ ≤ 3^r*2^(a+h)*(513*start v) := Nat.mul_le_mul_left _ cmp
      _ = (3^r*start v)*(513*2^(a+h)) := by ring
      _ ≤ (3^r*start v)*(5*3^(17+h)*2^r) := Nat.mul_le_mul_left _ rate.le
      _ = _ := by ring
  exact lt_of_le_of_lt (Nat.le_succ _) (Nat.lt_of_mul_lt_mul_left lt)

end CollatzMarks.LongReturn
