import CollatzMarks.Climbs.Reader

/-! At the missed bridge the original has a numerator deficit
of five. Follow its remaining halvings to an odd q. The next
ordinary tick is the first place a new length can help. -/
namespace CollatzMarks.Climbs
open Reverse
variable {n k u H q s : ℕ}

structure Site (n k u H q : ℕ) : Prop where
  hi : 2≤k
  src : n+5=2^(3*k)*u
  depth : 7≤H
  line : 2^H*q+5=3^(2*k+2)*u

theorem Site.phase (c : Site n k u H q) :
    3^(2*k)*u%128=29 ∧ 3^(2*k-1)*u%128=95 ∧ u%8=5 := by
  have h := c.line
  have div := dvd_mul_of_dvd_left (pow_dvd_pow 2 c.depth) q
  have hi := c.hi
  rw [pow_add 3,Nat.mul_right_comm] at h
  have low : 3^(2*k)*u%128=29 := by omega
  refine ⟨low,?_,?_⟩
  · rw [show 3^(2*k)=3*3^(2*k-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)],
      Nat.mul_assoc] at low
    omega
  have rem := (by decide : (3:ℕ)^2 ≡ 1 [MOD 8]).pow k
  rw [←pow_mul,one_pow] at rem
  have eq : 3^(2*k)*u%8=u%8 := (rem.mul_right u).trans (by rw [one_mul])
  omega

theorem Site.live (c : Site n k u H q) : 3≤u ∧ u%2=1 := by
  have := c.phase.2.2
  omega

private theorem drain (h q : ℕ) : (collatzStep^[h]) (2^h*q)=q := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply,pow_succ',Nat.mul_assoc]
    simpa [collatzStep] using ih

theorem Site.clock (c : Site n k u H q) :
    (collatzStep^[5*k+H+2]) n=q ∧ oddMoves n (5*k+H+2)=2*k+2 := by
  have hi := c.hi
  obtain ⟨go,fee,_⟩ := MinusFive.endpt (by omega) c.src
  let m := 3^(2*k)*u/128
  have phase := c.phase.1
  have loc : (collatzStep^[5*k]) n=2^7*m+24 := by unfold m;omega
  have e := c.line
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le c.depth
  rw [pow_add 2,Nat.mul_assoc,pow_add 3,Nat.mul_right_comm (3^_)] at e
  have val : 3^2*m+2=2^h*q := by unfold m;omega
  obtain ⟨hit,paid⟩ := Entrance.path (x:=24) (s:=7) (y:=2) (a:=2) (by decide +kernel) m
  rw [val] at hit
  have atNine : (collatzStep^[5*k+9]) n=2^h*q ∧ oddMoves n (5*k+9)=2*k+2 := by
    rw [oddMoves_add,fee,loc,Nat.add_comm (5*k),Function.iterate_add_apply,loc]
    exact ⟨hit,by rw [show 9=7+2 by decide,paid]⟩
  rw [show 5*k+(7+h)+2=5*k+9+h by omega,oddMoves_add,atNine.1,atNine.2,oddMoves_halves,
    Nat.add_comm (5*k+9),Function.iterate_add_apply,atNine.1,drain]
  simp

theorem Site.next (c : Site n k u H q) (odd : q%2=1) :
    (collatzStep^[5*k+H+3]) n=3*q+1 ∧ oddMoves n (5*k+H+3)=2*k+3 := by
  obtain ⟨go,fee⟩ := c.clock
  rw [show 5*k+H+3=5*k+H+2+1 by omega,oddMoves,fee,go,oddUpdate,if_neg (by omega),
    Function.iterate_succ_apply',go,collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  exact ⟨rfl,rfl⟩

theorem Site.slope (c : Site n k u H q) :
    2^H*(3*q+1)+15=3^(2*k+3)*u+2^H := by
  rw [show 2*k+3=2*k+2+1 by omega,pow_succ' 3,Nat.mul_assoc 3,←c.line]
  ring

end CollatzMarks.Climbs
