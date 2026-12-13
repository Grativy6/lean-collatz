import CollatzMarks.ClockGap.Locate
import CollatzMarks.ShortReturn.Intervals

/-! An off-diagonal earlier contact would revisit the meeting
point. Its long halving block makes such a return too expensive.
No assumption on the ultimate orbit is needed. -/
namespace CollatzMarks.ClockGap
open Reverse Entrance
open private weight_le budget_growth from CollatzMarks.MovingWindow
variable {n p j h b z a i k d m : ℕ}

theorem no_loop (positive : 0<z) (room : 4*3^b<2^(b+h))
    (live : 0<j) (fee : oddMoves (2^h*z) j≤b) :
    (collatzStep^[j]) (2^h*z)≠2^h*z := by
  intro same
  rcases lt_or_ge j h with early|deep
  · obtain ⟨w,eq⟩ := Nat.exists_eq_add_of_le early.le
    rw [eq,pow_add,Nat.mul_assoc,halve_pow] at same
    have le := Nat.pow_lt_pow_right (by decide : 1<2) live
    rw [pow_zero] at le
    have := Nat.mul_lt_mul_of_pos_right le (by positivity : 0<2^w*z)
    rw [Nat.one_mul] at this
    exact this.ne same
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le deep
  rw [oddMoves_add,halve_pow] at fee
  have bound := budget_growth (by omega : oddMoves z u≤b)
  rw [Nat.add_comm h u,Function.iterate_add_apply,halve_pow] at same
  rw [same] at bound
  have low : 2^h*z ≤ 2*weight (2^h*z) := by unfold weight;split <;> omega
  have upper : weight z≤2*z := (weight_le _).trans (by omega)
  have bad : 2^(b+h)*z≤4*3^b*z := by
    calc
      _ = 2^b*(2^h*z) := by rw [pow_add,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ low
      _ = 2*(2^b*weight (2^h*z)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 bound
      _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ upper)
      _ = _ := by ring
  exact room.not_ge (Nat.le_of_mul_le_mul_right bad positive)

theorem once (positive : 0<z) (room : 4*3^b<2^(b+h))
    (x : (collatzStep^[i]) n=2^h*z) (y : (collatzStep^[j]) n=2^h*z)
    (cx : oddMoves n i≤b) (cy : oddMoves n j≤b) : i=j := by
  have mono {q r : ℕ} (a : (collatzStep^[q]) n=2^h*z) (v : (collatzStep^[r]) n=2^h*z)
      (paid : oddMoves n r≤b) : r≤q := by
    by_contra! lt
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lt.le
    rw [oddMoves_add,a] at paid
    rw [Nat.add_comm q d,Function.iterate_add_apply,a] at v
    exact no_loop positive room (by omega : 0<d) (by omega) v
  exact Nat.le_antisymm (mono y x cx) (mono x y cy)

theorem incoming_lower (yes : fresh n p i) (point : (collatzStep^[i]) n=2^h*z)
    (positive : 0<z) (room : 4*3^b<2^(b+h)) (bound : oddMoves n i + d ≤ b) (lo : 6≤d)
    (visit : Seen p n d j) : i≤j := by
  by_contra! early
  obtain ⟨v,hv,u,go,paid⟩ := visit
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (by omega : v ≤ i)
  have bill := yes.1.2
  have later : (collatzStep^[u+c]) p=2^h*z := by
    rw [Nat.add_comm,Function.iterate_add_apply,go,←Function.iterate_add_apply,Nat.add_comm c v,←hc,point]
  have last : oddMoves n i=oddMoves n v+oddMoves ((collatzStep^[v]) n) c := by
    rw [hc,oddMoves_add]
  have cur : oddMoves p (u+c)=oddMoves p u+oddMoves ((collatzStep^[v]) n) c := by
    rw [oddMoves_add,go]
  have eq := once positive room (yes.1.1.trans point) later (by omega) (by omega)
  have align : v+15=u := by omega
  apply yes.2 v (by omega)
  rw [together,align]
  exact ⟨go,by rw [eq] at bill;omega⟩

end CollatzMarks.ClockGap
