import CollatzMarks.MinusFive.Bridge
import CollatzMarks.FiveExit.Catch

/-! The opposite reading misses the proposed clocks. It returns
exactly the pair q, 6q+1 already studied on the five exit. -/
namespace BridgeClient
open CollatzMarks MinusFive MinusFive.Bridge Reverse ExitBudget IntervalMap
variable {k n u : ℕ}

theorem split (hi : 2≤k) (src : n+5=2^(3*k)*u)
    (phase : 3^(2*k-1)*u%128=95) :
    let q := 27*(3^(2*k-1)*u/128)+20
    (collatzStep^[5*k+9]) n=q ∧ (collatzStep^[4*k+8]) (guest k u)=6*q+1 ∧
      oddMoves n (5*k+9)=2*k+2 ∧ oddMoves (guest k u) (4*k+8)=2*k+3 := by
  obtain ⟨go,fee,_⟩ := endpt (by omega) src
  have start : guest k u+1=2^(2*k-1)*u := by
    unfold guest
    have live : 0<u := by by_contra! no;rw [show u=0 by omega,Nat.mul_zero] at src;omega
    exact Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) live)
  have paid := rise_count (show 2^(2*k-1)∣guest k u+1 from ⟨u,start⟩)
  have out := end_eq start
  unfold endValue at out
  let m := 3^(2*k-1)*u/128
  rw [show 3^(2*k)=3*3^(2*k-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)],Nat.mul_assoc] at go
  have left : (collatzStep^[5*k]) n=2^7*(3*m)+280 := by unfold m;omega
  have right : (collatzStep^[2*(2*k-1)]) (guest k u)=2^6*(2*m)+94 := by unfold m;omega
  obtain ⟨a,b⟩ := Entrance.path (x:=280) (y:=20) (s:=7) (a:=2) (by decide +kernel) (3*m)
  obtain ⟨c,d⟩ := Entrance.path (x:=94) (y:=121) (s:=6) (a:=4) (by decide +kernel) (2*m)
  change (collatzStep^[5*k+9]) n=27*m+20 ∧
    (collatzStep^[4*k+8]) (guest k u)=6*(27*m+20)+1 ∧ _
  rw [show 4*k+8=2*(2*k-1)+(6+4) by omega,show 9=7+2 by decide,
    oddMoves_add,fee,left,b,oddMoves_add,paid,right,d,Nat.add_comm (5*k),Nat.add_comm (2*_),
    Function.iterate_add_apply,Function.iterate_add_apply (m:=6+4) (n:=2*(2*k-1)),
    left,right,a,c]
  omega

theorem bit (hi : 2≤k) (src : n+5=2^(3*k)*u) (low : 3^(2*k-1)*u%64=31) :
    (collatzStep^[5*k+9]) n=(collatzStep^[4*k+8]) (guest k u) ↔
      3^(2*k-1)*u%128=31 := by
  refine ⟨?_,fun yes => (clocks hi src yes).1⟩
  intro meet
  by_contra no
  obtain ⟨a,b,_⟩ := split hi src (by omega)
  omega

theorem later (hi : 2≤k) (src : n+5=2^(3*k)*u)
    (phase : 3^(2*k-1)*u%8192=5983) :
    (collatzStep^[5*k+17]) n=(collatzStep^[4*k+16]) (guest k u) ∧
    oddMoves n (5*k+17)=2*k+5 ∧ oddMoves (guest k u) (4*k+16)=2*k+5 := by
  let q := 27*(3^(2*k-1)*u/128)+20
  obtain ⟨a,b,left,right⟩ := split hi src (by omega)
  obtain ⟨join,one,two⟩ := FiveExit.equal_after_eight q (by unfold q;omega)
  rw [show 5*k+17=5*k+9+8 by omega,show 4*k+16=4*k+8+8 by omega,
    oddMoves_add,left,a,one,oddMoves_add _ (4*k+8),right,b,two,
    Nat.add_comm (5*k+9),Nat.add_comm (4*k+8),Function.iterate_add_apply,
    Function.iterate_add_apply (m:=8) (n:=4*k+8),a,b,join]
  exact ⟨rfl,by omega,by omega⟩

theorem remove (hi : 2≤k) (src : n+5=2^(3*k)*u)
    (phase : 3^(2*k-1)*u%128=31 ∨ 3^(2*k-1)*u%8192=5983) : ¬Minimum n := by
  rcases phase with early|late
  · exact excluded hi src early
  obtain ⟨pos,_,small⟩ := size hi src
  have lt := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans_lt small
  exact fun bad => lt.not_ge (bad.floor pos ⟨_,_,(later hi src late).1⟩)

set_option maxRecDepth 4096 in
theorem at23_again :
    let n := 3969739324662295507763195
    let p := 236614902297395199
    (collatzStep^[124]) n≠(collatzStep^[100]) p ∧
    (collatzStep^[132]) n=(collatzStep^[108]) p ∧
    oddMoves n 132=51 ∧ oddMoves p 108=51 := by
  have h : 3969739324662295507763195+5=2^(3*23)*6725 := by decide +kernel
  exact ⟨(bit (by decide) h (by decide +kernel)).not.mpr (by decide +kernel),
    later (by decide) h (by decide +kernel)⟩

#print axioms CollatzMarks.MinusFive.Bridge.arbitrarily_small
#print axioms BridgeClient.bit
#print axioms BridgeClient.remove
#print axioms BridgeClient.at23_again

end BridgeClient
