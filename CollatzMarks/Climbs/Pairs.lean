import CollatzMarks.Climbs.Realize

/-! The reader always returns pairs of adjacent lengths.
A change of one in the exponent replaces p by 2p+1. The two
leading climbs meet before the end of the local calculation. -/
namespace CollatzMarks.Climbs
open Reverse
variable {u H b q s y j : ℕ}

private theorem mates (par : 3^s*u%4=3) (pos : 0<H) :
    Last u s y H (b+1) ↔ Last u (s+1) y H b := by
  let x := 3^s*u-1
  let z := 3^(s+1)*u-1
  let p := x/2
  have up : z=2*(3*p+1) := by
    unfold z p x;rw [pow_succ',Nat.mul_assoc];omega
  have left : collatzStep x=p := by
    rw [collatzStep,if_pos (by rw [Nat.even_iff];unfold x;omega)]
  have odd : p%2=1 := by unfold p x;omega
  have step : (collatzStep^[2]) x=3*p+1 := by
    change collatzStep (collatzStep x)=_
    rw [left,collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  have paid : oddMoves x 2=1 := by
    simp [oddMoves,oddUpdate,left,odd,show x%2=0 by unfold x;omega]
  have right : (collatzStep^[1]) z=3*p+1 := by rw [up];simp [collatzStep]
  have fee : oddMoves z 1=0 := by simp [up,oddMoves,oddUpdate]
  let t := H+b-1
  change ((collatzStep^[H+(b+1)]) x=y ∧ oddMoves x (H+(b+1))=b+1) ↔
    (collatzStep^[H+b]) z=y ∧ oddMoves z (H+b)=b
  rw [show H+(b+1)=2+t by unfold t;omega,show H+b=1+t by unfold t;omega,
    oddMoves_add,paid,step,oddMoves_add,fee,right,Nat.add_comm 2 t,Nat.add_comm 1 t,
    Function.iterate_add_apply,Function.iterate_add_apply (m:=t) (n:=1),step,right]
  omega

private theorem in_list (odd : u%2=1) (shape : y%6=4) (R : ℕ)
    (line : 2^H*y+15=3^R*u+2^H) (eq : s+b=R) :
    b∈choices H ↔ Last u s y H b := by
  rw [member,accepts_iff odd shape line eq]
  apply and_iff_right_of_imp
  intro yes
  have par := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=s)).mul (Nat.odd_iff.mpr odd))
  have tail := (envelope (by omega : (3^s*u-1)%2=0) (H+b)).pairs
  rw [yes.2] at tail
  omega

theorem paired (depth : 7≤H) (j : ℕ) :
    2*j+1∈choices H ↔ 2*j+2∈choices H := by
  obtain ⟨n,_,_,_,u,q,g⟩ := sample (by omega : 2≤j+2) depth (by decide : 0<1) 0 0 0
  have rem := g.phase.2.2
  have shape : (3*q+1)%6=4 := by have := g.odd;omega
  rw [in_list (s:=6) g.live.2 shape _ g.slope (by omega),
    in_list (s:=5) g.live.2 shape _ g.slope (by omega)]
  exact (mates (s:=5) (b:=2*j+1) (by omega : 3^5*u%4=3) (by omega)).symm

private theorem unbroken {x : ℕ} (zero : oddMoves x j=0) :
    2^j*((collatzStep^[j]) x)=x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [oddMoves,oddUpdate] at zero
    split at zero
    · rename_i even
      rw [Function.iterate_succ_apply',collatzStep,if_pos (Nat.even_iff.mpr even),
        pow_succ,Nat.mul_assoc,show 2*(((collatzStep^[j]) x)/2)=(collatzStep^[j]) x by omega]
      exact ih (by omega)
    omega

theorem no_zero (depth : 7≤H) : 0∉choices H := by
  obtain ⟨n,_,_,_,u,q,g⟩ := sample (by decide : 2≤2) depth (by decide : 0<1) 0 0 0
  have shape : (3*q+1)%6=4 := by have := g.odd;omega
  rw [in_list (s:=7) g.live.2 shape _ g.slope rfl]
  rintro ⟨hit,bill⟩
  have h := unbroken bill
  rw [hit,Nat.add_zero] at h
  have slope : 2^H*(3*q+1)+15=3^7*u+2^H := g.slope
  have := Nat.pow_le_pow_right (by decide : 0<2) depth
  omega

end CollatzMarks.Climbs
