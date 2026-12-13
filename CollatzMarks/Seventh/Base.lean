import CollatzMarks.Fifth.Earlier

/-! Compare the two last edges at an odd target step. Double the
meeting twice on a fresh entrance, so the older inverse machinery
can start above n even when the meeting itself is below n. -/
namespace CollatzMarks.Seventh
open Across MovingCut Reverse Entrance Thin Fifth
open private count_le from CollatzMarks.Window
variable {n y z h p b : ℕ}

theorem half_back (no : y%12≠5) (block : y%3≠1) :
    Comes n h y ↔ Comes n h (2*y) := by
  constructor
  · rintro ⟨p,lt,tag,j,hit,fee⟩
    cases j with
    | zero => rw [Function.iterate_zero_apply] at hit;omega
    | succ j =>
      rw [Function.iterate_succ_apply',collatzStep] at hit
      simp only [Nat.even_iff] at hit
      rw [oddMoves] at fee
      split at hit
      · exact ⟨p,lt,tag,j,by omega,by omega⟩
      omega
  rintro ⟨p,lt,tag,j,hit,fee⟩
  obtain ⟨step,cost,_⟩ := VisitRay.halve (by omega : (collatzStep^[j]) p%2=0)
  exact ⟨p,lt,tag,j+1,by omega,by omega⟩

theorem fresh (odd : z%2=1) :
    Comes n (h+1) (3*z+1) ↔ Comes n h z ∨ Comes n (h+1) (4*(3*z+1)) := by
  have prev : Comes n (h+1) (2*(3*z+1)) ↔ Comes n (h+1) (4*(3*z+1)) := by
    rw [half_back (by omega : (2*(3*z+1))%12≠5) (by omega)]
    rw [show 2*(2*(3*z+1))=4*(3*z+1) by ring]
  rw [←prev]
  constructor
  · rintro ⟨p,lt,tag,j,hit,fee⟩
    cases j with
    | zero => rw [Function.iterate_zero_apply] at hit;omega
    | succ j =>
      rw [Function.iterate_succ_apply',collatzStep] at hit
      simp only [Nat.even_iff] at hit
      rw [oddMoves,oddUpdate] at fee
      split at hit
      · exact .inr ⟨p,lt,tag,j,by omega,by omega⟩
      next e =>
        rw [if_neg e] at fee
        exact .inl ⟨p,lt,tag,j,by omega,by omega⟩
  rintro (⟨p,lt,tag,j,hit,fee⟩|⟨p,lt,tag,j,hit,fee⟩)
  · obtain ⟨step,cost,_⟩ := VisitRay.triple (by omega : (collatzStep^[j]) p%2≠0)
    exact ⟨p,lt,tag,j+1,by omega,by omega⟩
  obtain ⟨step,cost,_⟩ := VisitRay.halve (by omega : (collatzStep^[j]) p%2=0)
  exact ⟨p,lt,tag,j+1,by omega,by omega⟩

/-- Only the lower scale estimate is needed in this direction.
Choose the enclosing unit interval before using the old bound. -/
theorem lower (mark : n%12=5) (odd : y%2=1) (floor : 2^b*n ≤ y+1)
    (yes : Comes n 12 y) : Reach b 0 y := by
  let v := (y+1)/2^b
  have pos := Nat.two_pow_pos b
  have le : n≤v := (Nat.le_div_iff_mul_le pos).mpr (by rwa [Nat.mul_comm])
  have frame : Band v b 0 y := by
    unfold Band
    rw [pow_zero,one_mul,Nat.mul_succ]
    refine ⟨Nat.mul_div_le _ _,?_⟩
    have := Nat.mod_add_div (y+1) (2^b)
    have h := Nat.mod_lt (y+1) pos
    unfold v;omega
  obtain ⟨p,lt,m,j,hit,cost⟩ := yes
  obtain ⟨w,there,duration⟩ := Cycle.ordinary_to_short odd hit
  have fee := (Incoming.profile_bill w p).1
  rw [duration] at fee
  have pay : 0+odds w p ≤ 12 := by omega
  exact ⟨p,m,w,there,pay,multiplier m (by omega) frame (by decide) there pay⟩

/-- A strict gap of one part in 75 pays for the offset, even when
the old unit interval is too narrow for this branch. -/
theorem upper (room : 74*(y+1)<75*2^b*(n+1)) (yes : Reach b 0 y) :
    Comes n 12 y := by
  obtain ⟨p,m,j,there,price,gain⟩ := yes
  rw [Nat.zero_add] at price gain
  have gap := (VisitRay.separate short_gap price (b+j)).1 gain
  have bound := (Side.scaled (Nat.add_sub_of_le (show odds j p ≤ j from count_le ..))).1
  rw [there] at bound
  have below : (74*3^odds j p)*(p+1)<(74*3^odds j p)*(n+1) := calc
    _ = 74*(3^odds j p*(p+1)) := by ring
    _ ≤ 74*(2^j*(y+1)) := Nat.mul_le_mul_left _ bound
    _ = 2^j*(74*(y+1)) := by ring
    _ < 2^j*(75*2^b*(n+1)) := Nat.mul_lt_mul_of_pos_left room (by positivity)
    _ = ((74+1)*2^(b+j))*(n+1) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ gap
  obtain ⟨fee,hit⟩ := Incoming.profile_bill j p
  exact ⟨p,by have := Nat.lt_of_mul_lt_mul_left below;omega,m,_,hit.trans there,fee.trans_le price⟩

end CollatzMarks.Seventh
