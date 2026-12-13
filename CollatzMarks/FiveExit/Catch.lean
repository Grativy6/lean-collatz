import CollatzMarks.FiveExit.Stop

/-! The proposed partner reaches 2q while the original heads
toward 6q+1. Halving 2q and applying the same eight ordinary
steps to both numbers is sufficient when q ≡ 46 modulo 64. -/
namespace CollatzMarks.FiveExit
open Beyond Entrance Reverse
variable {k n x d m : ℕ}

theorem equal_after_eight (q : ℕ) (tag : q%64=46) :
    (collatzStep^[8]) q=(collatzStep^[8]) (6*q+1) ∧
    oddMoves q 8=3 ∧ oddMoves (6*q+1) 8=2 := by
  have a := path (s:=5) (x:=46) (y:=40) (a:=3) (by decide +kernel) (2*(q/64))
  have b := path (s:=6) (x:=277) (y:=13) (a:=1) (by decide +kernel) (6*(q/64))
  rw [show 2^5*(2*(q/64))+46=q by omega] at a
  rw [show 2^6*(6*(q/64))+277=6*q+1 by omega] at b
  have x : (collatzStep^[7]) (6*q+1)=18*(q/64)+13 := b.1.trans (by ring)
  have y : oddMoves (6*q+1) 7=1 := b.2
  refine ⟨?_,a.2,?_⟩
  · rw [show 8=7+1 by decide,Function.iterate_succ_apply' _ _ (6*q+1),x,collatzStep,
      if_neg (by rw [Nat.even_iff];omega)]
    exact a.1.trans (by omega)
  rw [show 8=7+1 by decide,oddMoves,y,x,oddUpdate,if_neg (by omega)]

theorem scene (chain : Chain n (pairs k) x) (high : 9≤k) (tag : x%2048=1477) :
    Scene n k x (18*(x/2048)+13) ⟨9,2,71,233,4,9⟩ :=
  ⟨chain,high,by omega,by norm_num [code];omega,
    .inl (by omega),by decide +kernel⟩

theorem reach (chain : Chain n (pairs k) x) (tag : x%2048=1477) :
    (collatzStep^[12*k+12]) n=18*(x/2048)+13 ∧
    oddMoves n (12*k+12)=A k := by
  obtain ⟨go,price⟩ := original chain (by omega) 4 (by decide)
  have b := path (s:=6) (x:=277) (y:=13) (a:=1) (by decide +kernel) (6*(x/2048))
  rw [show 2^6*(6*(x/2048))+277=(3*x+1)/2^4 by omega] at b
  rw [show 12*k+12=12*k+1+4+(6+1) by omega,oddMoves_add,go,price,b.2,
    Nat.add_comm (12*k+1+4),Function.iterate_add_apply,go]
  exact ⟨b.1.trans (by ring),rfl⟩

theorem original_clock (chain : Chain n (pairs k) x) (rem : x%32=5) :
    (collatzStep^[12*k+5]) n=6*(x/32)+1 ∧ oddMoves n (12*k+5)=5*k+1 := by
  obtain ⟨go,fee⟩ := original chain (by omega) 4 (by decide)
  exact ⟨go.trans (by omega),fee⟩

theorem companion_clock (chain : Chain n (pairs (k+3)) x) (rem : x%32=5) :
    0<partner n ∧ partner n<n ∧
    (collatzStep^[12*k+12]) (partner n)=x/32 ∧
    oddMoves (partner n) (12*k+12)=5*k+4 := by
  obtain ⟨pos,lt,eq,count⟩ := match_scale chain
  obtain ⟨out,cost⟩ := last_block eq (by omega)
  rw [show (x-5)/16=2*(x/32) by omega] at out
  have before : (collatzStep^[12*k+11]) (partner n)=2*(x/32) ∧
      oddMoves (partner n) (12*k+11)=5*k+4 := by
    rw [oddMoves_add,count,cost,Nat.add_comm (12*k),Function.iterate_add_apply,out]
    exact ⟨rfl,rfl⟩
  rw [show 12*k+12=12*k+11+1 by omega,oddMoves,before.2,before.1,
    Function.iterate_succ_apply',before.1]
  exact ⟨pos,lt,by simp [collatzStep],by simp [oddUpdate]⟩

theorem clocks (chain : Chain n (pairs (k+3)) x) (tag : x%2048=1477) :
    0<partner n ∧ partner n<n ∧
    (collatzStep^[12*k+20]) (partner n)=(collatzStep^[12*k+49]) n ∧
    oddMoves (partner n) (12*k+20)+11=oddMoves n (12*k+49) := by
  have rem : x%32=5 := by omega
  obtain ⟨pos,low,early,bill⟩ := companion_clock chain rem
  obtain ⟨other,price⟩ := original_clock chain rem
  obtain ⟨join,p,q⟩ := equal_after_eight (x/32) (by omega)
  rw [show 12*k+20=12*k+12+8 by omega,show 12*k+49=12*(k+3)+5+8 by omega,
    oddMoves_add,oddMoves_add n,early,bill,other,price,p,q,
    Nat.add_comm (12*k+12),Nat.add_comm (12*(k+3)+5),Function.iterate_add_apply,
    Function.iterate_add_apply (m:=8) (n:=12*(k+3)+5),early,other,join]
  exact ⟨pos,low,rfl,by omega⟩

end CollatzMarks.FiveExit
