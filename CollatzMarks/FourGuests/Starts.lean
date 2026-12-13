import CollatzMarks.FourGuests.Routes

/-! Produce the four starts, their clocks and their counts.
The last start is exactly two less than the original. -/
namespace CollatzMarks.FourGuests
open Mirror MinusFive Reverse
variable {n k u v a p j b : ℕ}

def guest (n b : ℕ) := 3^(2*b+1)*(n+5)/2^(3*b+2)-5

theorem order (large : 1000<n) :
    0<guest n 0 ∧ guest n 0<guest n 1 ∧ guest n 1<guest n 2 ∧ guest n 2<n-2 := by
  norm_num [guest];omega

theorem Row.number (c : Row n k u v) (small : b≤2) :
    2^(3*b+2)*(guest n b+5)=3^(2*b+1)*(n+5) := by
  have hi := c.big
  have div := dvd_mul_of_dvd_right (show 2^(3*b+2)∣n+5 by
    rw [c.source];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _) (3^(2*b+1))
  have low : 5≤3^(2*b+1)*(n+5)/2^(3*b+2) := by
    have := c.large.1
    clear * - this small
    interval_cases b <;> norm_num <;> omega
  rw [guest,Nat.sub_add_cancel low,Nat.mul_div_cancel' div]

theorem Row.direct (c : Row n k u v) (r : Route n k p j a) :
    0<p ∧ p<n ∧ (collatzStep^[j]) p=16*v ∧ oddMoves p j=a ∧ a≤2*k := by
  have full := c.large.1
  have hi := c.big
  have line : 3^(2*k)*(2*u)=16*v+14 := by rw [Nat.mul_left_comm,←c.phase];omega
  rcases r with ⟨b,small,eq,ticks,bill⟩|⟨near,ticks,bill⟩
  · have same : p=guest n b := by
      rw [←c.number small] at eq
      have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) eq
      omega
    have low : 0<p ∧ p<n := by
      have := order full
      interval_cases b <;> omega
    let s := k-b-1
    have dur : j=5*s+1 := by unfold s;omega
    obtain ⟨go,cost⟩ := from_five s
    rw [←dur] at go cost
    have start : p+5=2^(j-count 5 j)*(2*(3^(2*b+1)*u)) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (3*b+2))
      rw [eq,c.source,←Nat.mul_assoc (2^_),←pow_add,←Nat.mul_assoc (2^_),←pow_succ,
        show 3*b+2+(j-count 5 j)+1=3*k by omega]
      ring
    obtain ⟨hit,paid⟩ := Mirror.realize (dvd_mul_right 2 _) start
    rw [go,Nat.mul_left_comm _ 2,←Nat.mul_assoc (3^_),←pow_add,
      show count 5 j+(2*b+1)=2*k by omega, Nat.mul_left_comm 2,line] at hit
    exact ⟨low.1,low.2,by omega,by omega,by omega⟩
  obtain ⟨go,cost⟩ := from_seven (k-1)
  rw [show 5*(k-1)+4=j by omega] at go cost
  have start : p+7=2^(j-count 7 j)*(2*u) := by
    rw [←Nat.mul_assoc,←pow_succ,show j-count 7 j+1=3*k by omega,←c.source]
    omega
  obtain ⟨hit,paid⟩ := Mirror.realize (dvd_mul_right 2 _) start
  rw [go,show count 7 j=2*k by omega,line] at hit
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

end CollatzMarks.FourGuests
