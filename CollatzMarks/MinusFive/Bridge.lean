import CollatzMarks.MinusFive.Powers

/-! A small competing start on a different exit. The two clocks
are independent. Both paths spend exactly the same number of
odd moves. No assertion about first arrival is needed. -/
namespace CollatzMarks.MinusFive.Bridge
open Beyond ExitBudget Reverse IntervalMap
variable {k n u : ℕ}

def guest (k u : ℕ) := 2^(2*k-1)*u-1

theorem size (hi : 2≤k) (src : n+5=2^(3*k)*u) :
    guest k u>0 ∧ 2^(k+1)*(guest k u+1)=n+5 ∧ 2^(k+1)*guest k u<n := by
  have live : 0<u := by by_contra! no;rw [show u=0 by omega,Nat.mul_zero] at src;omega
  have high := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤2*k-1)
  have big := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤k+1)
  have le := Nat.le_mul_of_pos_right (2^(2*k-1)) live
  have start : guest k u+1=2^(2*k-1)*u := by unfold guest;omega
  have eq : 2^(k+1)*(guest k u+1)=n+5 := by
    rw [start,←Nat.mul_assoc,←pow_add,show k+1+(2*k-1)=3*k by omega,src]
  have cost := eq
  rw [Nat.mul_succ] at cost
  omega

/-- The same downstream target occurs for two entire arithmetic
progressions. The final odd move on the left is unpaired. -/
theorem joint (m : ℕ) :
    (collatzStep^[9]) (384*m+88)=162*m+40 ∧
    oddMoves (384*m+88) 9=3 ∧
    (collatzStep^[10]) (128*m+30)=162*m+40 ∧
    oddMoves (128*m+30) 10=4 := by
  obtain ⟨go,paid⟩ := Entrance.path (x:=88) (s:=6) (y:=13) (a:=2) (by decide +kernel) (6*m)
  obtain ⟨hit,bill⟩ := Entrance.path (x:=30) (s:=6) (y:=40) (a:=4) (by decide +kernel) (2*m)
  rw [show 2^6*(6*m)=384*m by ring,show 3^2*(6*m)=54*m by ring] at go
  rw [show 2^6*(6*m)=384*m by ring] at paid
  rw [show 2^6*(2*m)=128*m by ring,show 3^4*(2*m)=162*m by ring] at hit
  rw [show 2^6*(2*m)=128*m by ring] at bill
  rw [show 9=6+2+1 by decide,Function.iterate_succ_apply',go,collatzStep,
    if_neg (by rw [Nat.even_iff];omega),oddMoves,paid,go,oddUpdate,if_neg (by omega)]
  exact ⟨by omega,rfl,hit,bill⟩

theorem clocks (hi : 2≤k) (src : n+5=2^(3*k)*u)
    (phase : 3^(2*k-1)*u%128=31) :
    (collatzStep^[5*k+9]) n=(collatzStep^[4*k+8]) (guest k u) ∧
    oddMoves n (5*k+9)=2*k+3 ∧ oddMoves (guest k u) (4*k+8)=2*k+3 := by
  obtain ⟨go,fee,_⟩ := endpt (by omega) src
  have start : guest k u+1=2^(2*k-1)*u := by
    unfold guest
    apply Nat.sub_add_cancel
    have live : 0<u := by by_contra! no;rw [show u=0 by omega,Nat.mul_zero] at src;omega
    exact Nat.mul_pos (Nat.two_pow_pos _) live
  have paid := rise_count (show 2^(2*k-1)∣guest k u+1 from ⟨u,start⟩)
  have out := end_eq start
  unfold endValue at out
  let m := (3^(2*k-1)*u)/128
  rw [show 3^(2*k)=3*3^(2*k-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)],Nat.mul_assoc] at go
  have left : (collatzStep^[5*k]) n=384*m+88 := by unfold m;omega
  have right : (collatzStep^[2*(2*k-1)]) (guest k u)=128*m+30 := by unfold m;omega
  obtain ⟨a,b,c,d⟩ := joint m
  rw [show 4*k+8=2*(2*k-1)+10 by omega,oddMoves_add,fee,left,b,oddMoves_add,paid,right,d,
    Nat.add_comm (5*k),Nat.add_comm (2*_),Function.iterate_add_apply,
    Function.iterate_add_apply (m:=10) (n:=2*(2*k-1)),left,right,a,c]
  omega

theorem excluded (hi : 2≤k) (src : n+5=2^(3*k)*u)
    (phase : 3^(2*k-1)*u%128=31) : ¬Minimum n := by
  obtain ⟨pos,_,drop⟩ := size hi src
  have lt := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans_lt drop
  exact fun bad => lt.not_ge (bad.floor pos ⟨_,_,(clocks hi src phase).1⟩)

theorem arbitrarily_small (k B : ℕ) (hi : 2≤k) :
    ∃ n>B, ∃ u, n+5=2^(3*k)*u ∧ 3^(2*k-1)*u%128=31 ∧
      ∃ p>0, 2^(k+1)*p<n ∧ (collatzStep^[5*k+9]) n=(collatzStep^[4*k+8]) p ∧
        oddMoves n (5*k+9)=2*k+3 ∧ oddMoves p (4*k+8)=2*k+3 := by
  have unit : Nat.Coprime (3^(2*k-1)) 128 := (by decide : Nat.Coprime 3 128).pow_left _
  let x := Nat.chineseRemainder unit 0 31
  obtain ⟨v,div⟩ := Nat.modEq_zero_iff_dvd.mp x.property.1
  let u := v+128*(B+1)
  let n := 2^(3*k)*u-5
  have le := Nat.le_mul_of_pos_left u (Nat.two_pow_pos (3*k))
  have big : B<n := by unfold n u at *;omega
  have src : n+5=2^(3*k)*u := by unfold n u at *;omega
  have rem : 3^(2*k-1)*u%128=31 := by
    have same : u ≡ v [MOD 128] := Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)
    have tag := same.mul_left (3^(2*k-1))
    rw [←div] at tag
    exact tag.trans x.property.2
  obtain ⟨pos,_,drop⟩ := size hi src
  exact ⟨n,big,u,src,rem,_,pos,drop,clocks hi src rem⟩

theorem at23 :
    let n := 2951479051793528258555
    let p := 175921860444159
    16777216*p<n ∧
    (collatzStep^[124]) n=(collatzStep^[100]) p ∧
    oddMoves n 124=49 ∧ oddMoves p 100=49 := by
  exact ⟨by decide +kernel,clocks (k:=23) (u:=5) (by decide) (by decide +kernel) (by decide +kernel)⟩

end CollatzMarks.MinusFive.Bridge
