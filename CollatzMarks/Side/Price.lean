import CollatzMarks.Side.Eleven
import CollatzMarks.OrdinaryPeriod

/-! At the fifth halving of the eleven-rise case, five extra odd
updates still buy no meeting. Six suffice. The terminal halving
permits a new arrival only through its odd predecessor. -/
namespace CollatzMarks.Side
open Entrance Reverse Thin FirstCheckpoint Route
variable {p j h k : ℕ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem short_tree : tree true (bound larger) 57 oldGuest=true := by decide +kernel

theorem at_most_sixty (lt : p<home (family j)) (mark : p%12=5)
    {b : ℕ} (early : b≤60) (hit : (collatzStep^[b]) p=oldGuest.value j) : False := by
  have small : p<larger.value j := by rw [←(formulas j).1];omega
  have safe : SafeAt true (bound larger) oldGuest j 60 := by
    intro a low accepts i cost
    exact tree_ok short_tree j a low accepts i (by simp at cost;omega)
  exact read_checkpoint (n:=larger) (by decide) (by decide) safe (by decide) small mark early hit

theorem expensive (lt : p<home (family j)) (mark : p%12=5) :
    ¬AtCost p (oldGuest.value j) 23 := by
  rintro ⟨b,hit,cost⟩
  have large : p<oldGuest.value j := by
    have h := (formulas j).1
    unfold oldGuest larger Line.value at *
    dsimp at *;omega
  have odd : oldGuest.value j%2=1 := by unfold oldGuest Line.value;dsimp;omega
  obtain ⟨t,go,steps⟩ := Cycle.ordinary_to_short odd hit
  have moves := (Incoming.profile_bill t p).1
  rw [steps] at moves
  have low : odds t p≤23 := moves ▸ cost
  have le : t≤37 := by
    by_contra! no
    have est := slack p t (h:=t-23) (by omega)
    rw [go,show t-(t-23)=23 by omega] at est
    have high : 2*3^23≤oldGuest.value j := by unfold oldGuest Line.value;dsimp;omega
    have bigger : 2*3^23 ≤ 2^t := (by decide : 2*3^23≤2^38).trans
      (Nat.pow_le_pow_right (by decide) no)
    have a := Nat.mul_le_mul_right (oldGuest.value j) bigger
    have b1 := Nat.mul_le_mul_left (3^23) large.le
    have b2 := Nat.mul_le_mul_right (2^t) high
    have b3 := Nat.mul_le_mul_left (3^23) (Nat.pow_le_pow_right (by decide : 0<2)
      (show t-23≤t by omega))
    rw [Nat.mul_assoc] at a b2
    rw [Nat.mul_comm (oldGuest.value j)] at b2
    rw [Nat.mul_succ,Nat.mul_add] at est
    have := Nat.two_pow_pos t
    omega
  exact at_most_sixty lt mark (by omega) hit

end CollatzMarks.Side
