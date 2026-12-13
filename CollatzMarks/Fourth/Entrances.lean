import CollatzMarks.Fourth.Peel

/-! The fourth step can add a visitor even when the first three
legs had none. All the tests reuse the existing twelve-odd tree. -/
namespace CollatzMarks.Fourth
open MovingCut Across Reverse Entrance
variable {n r s u : ℕ}

def Extra4 (n : ℕ) := Reach 1 0 (2*n+1) ∨ Reach 5 0 (32*n+21) ∨
    Reach 7 0 (128*n+85) ∨ Reach 7 0 (128*n+99)

set_option maxHeartbeats 1200000 in
theorem gates (mark : n%12=5) :
    (∃ r s u, Door n r s u ∧ Reach (r+s) 0 u) ↔ Extra4 n := by
  constructor
  · rintro ⟨r,s,u,⟨odd,x,xodd,eq,last⟩,ok⟩
    obtain ⟨unit,_,lim⟩ := bounds ok
    have what : (r+s=1 ∧ u=2*n+1) ∨ (r+s=5 ∧ u=32*n+21) ∨
        (r+s=7 ∧ u=128*n+85) ∨ (r+s=7 ∧ u=128*n+99) := by
      clear ok
      have low : 1≤s := by by_contra! h;rw [show s=0 by omega,pow_zero,one_mul] at last;omega
      have rs : r≤6 := by omega
      have ss : s≤7 := by omega
      interval_cases r <;> interval_cases s <;> norm_num at eq last ⊢ <;> omega
    unfold Extra4
    rcases what with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] at ok <;> tauto
  rintro (a|a|a|a)
  · exact ⟨0,1,_,⟨by omega,3*n+2,by omega,by norm_num;omega,by norm_num;omega⟩,a⟩
  · exact ⟨0,5,_,⟨by omega,3*n+2,by omega,by norm_num;omega,by norm_num;omega⟩,a⟩
  · exact ⟨0,7,_,⟨by omega,3*n+2,by omega,by norm_num;omega,by norm_num;omega⟩,a⟩
  exact ⟨6,1,_,⟨by omega,192*n+149,by omega,by norm_num;omega,by norm_num;omega⟩,a⟩

theorem odd_cut (mark : n%12=5) (arm : n%8=1) :
    By n 4 ↔ By n 3 ∨ Extra4 n := by
  obtain ⟨base,fee⟩ := first_three mark
  obtain ⟨step,price,_⟩ := VisitRay.triple (by omega : (collatzStep^[3]) n%2≠0)
  let y := (collatzStep^[4]) n
  change y=_ at step
  change oddMoves n 4=_ at price
  have line : 4*y=9*n+7 := by omega
  have high : n≤y := by omega
  rw [←gates mark]
  constructor
  · rintro ⟨p,lt,m,visit⟩
    have atY : AtCost p y (13+1) := by
      have e := at_last.mp visit
      rwa [show oddMoves n 4+12=13+1 by omega] at e
    obtain ⟨c,x,odd,eq,yes⟩ := (peel high lt).mp atY
    rcases c with _|(_|r)
    · rw [pow_zero,one_mul] at eq
      have same : x=(collatzStep^[3]) n := by omega
      exact .inl ⟨p,lt,m,at_last.mpr (by rw [fee,←same];exact yes)⟩
    · rw [pow_one] at eq;omega
    rw [show r+1+1=r+2 by rfl,pow_add,Nat.mul_assoc,show 2^2*y=9*n+7 from line] at eq
    have big : n≤x := by have := Nat.le_mul_of_pos_left (9*n+7) (Nat.two_pow_pos r);omega
    obtain ⟨s,u,par,last,early⟩ := (peel (d:=12) big lt).mp yes
    have door : Door n r s u := ⟨par,x,odd,eq,last⟩
    exact .inr ⟨r,s,u,door,(allow mark door).mp ⟨p,lt,m,early⟩⟩
  rintro (before|⟨r,s,u,door,ok⟩)
  · exact monotone (by decide) before
  obtain ⟨p,lt,m,early⟩ := (allow mark door).mpr ok
  obtain ⟨par,x,odd,eq,last⟩ := door
  have big : n≤x := by have := Nat.le_mul_of_pos_left (9*n+7) (Nat.two_pow_pos r);omega
  have yes : AtCost p x 13 := (peel big lt).mpr ⟨s,u,par,last,early⟩
  have final : 3*x+1=2^(r+2)*y := by rw [pow_add,Nat.mul_assoc,show 2^2*y=9*n+7 from line,eq]
  refine ⟨p,lt,m,at_last.mpr ?_⟩
  rw [show oddMoves n 4+12=13+1 by omega]
  exact (peel high lt).mpr ⟨r+2,x,odd,final,yes⟩

end CollatzMarks.Fourth
