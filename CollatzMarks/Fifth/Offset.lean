import CollatzMarks.Fourth.Exit
import CollatzMarks.VisitRay.Separation

/-! The next two cuts put an inverse target just over the old
scale interval. Its extra half-unit fits in the strict power gap. -/
namespace CollatzMarks.Fifth
open Across MovingCut Reverse Entrance Thin
open private count_le from CollatzMarks.Window
variable {n p b x i : ℕ}

def Offset (n b x : ℕ) :=
  2^b*(n+1) ≤ x+1 ∧ 2*(x+1) ≤ 2^b*(2*n+3)

theorem short_gap : VisitRay.Spaced 74 12 := by
  have table : ∀ j ∈ List.range 12, VisitRay.Near 74 (j+1) := by decide +kernel
  refine ⟨by decide,?_⟩
  rintro (_ | j) lo hi
  · omega
  exact table j (List.mem_range.mpr (by omega))

theorem fits (mark : n%12=5) (high : 37≤n) (odd : x%2=1) (range : Offset n b x) :
    (∃ p<n, p%12=5 ∧ AtCost p x 12) ↔ Reach b 0 x := by
  have band : Band (n+1) b 0 x := by
    obtain ⟨lo,hi⟩ := range
    unfold Band
    rw [pow_zero,one_mul]
    refine ⟨lo,?_⟩
    rw [Nat.mul_add (2^b),Nat.mul_left_comm (2^b) 2] at hi
    rw [Nat.mul_succ,Nat.mul_succ];omega
  constructor
  · rintro ⟨p,small,m,j,hit,cost⟩
    obtain ⟨w,there,duration⟩ := Cycle.ordinary_to_short odd hit
    have fee := (Incoming.profile_bill w p).1
    rw [duration] at fee
    have pay : 0+odds w p ≤ 12 := by omega
    exact ⟨p,m,w,there,pay,multiplier m (by omega) band (by decide) there pay⟩
  rintro ⟨p,m,j,there,price,gain⟩
  rw [Nat.zero_add] at price gain
  have gap := (VisitRay.separate short_gap price (b+j)).1 gain
  have upper := (Side.scaled (Nat.add_sub_of_le (show odds j p ≤ j from count_le ..))).1
  rw [there] at upper
  have below : (150*3^odds j p)*(p+1) < (150*3^odds j p)*(n+1) := calc
    _ = 150*(3^odds j p*(p+1)) := by ring
    _ ≤ 150*(2^j*(x+1)) := Nat.mul_le_mul_left _ upper
    _ = (75*2^j)*(2*(x+1)) := by ring
    _ ≤ (75*2^j)*(2^b*(2*n+3)) := Nat.mul_le_mul_left _ range.2
    _ = ((74+1)*2^(b+j))*(2*n+3) := by rw [pow_add];ring
    _ ≤ (74*3^odds j p)*(2*n+3) := Nat.mul_le_mul_right _ gap
    _ = 3^odds j p*(74*(2*n+3)) := by ring
    _ < 3^odds j p*(150*(n+1)) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := by ring
  obtain ⟨fee,hit⟩ := Incoming.profile_bill j p
  exact ⟨p,by have := Nat.lt_of_mul_lt_mul_left below;omega,m,_,hit.trans there,fee.trans_le price⟩

end CollatzMarks.Fifth
