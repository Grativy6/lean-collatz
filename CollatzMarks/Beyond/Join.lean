import CollatzMarks.Beyond.Partner

/-! Exact forward clocks for arbitrarily late meetings. -/
namespace CollatzMarks.Beyond
open Entrance Reverse
variable {n t x v : ℕ}

def exitAt (n t : ℕ) := (collatzStep^[12*t]) n

theorem scaled (chain : Chain n (pairs t) x) :
    exitAt n t=x ∧ oddMoves n (12*t)=5*t := by
  have go := chain.run
  rwa [(lengths t).1,(lengths t).2.1] at go

theorem match_scale (chain : Chain n (pairs (t+3)) x) :
    let p := partner n
    let v := (collatzStep^[12*t]) p
    0<p ∧ p<n ∧ 81*v+161=8*x ∧ oddMoves p (12*t)=5*t := by
  have div := chain_div chain
  have low := (pow_dvd_pow 2 (by omega : 18≤7*(t+3)+1)).trans div
  obtain ⟨pos,lt,val⟩ := route low
  have room := (pow_dvd_pow 2 (by omega : 18+7*t≤7*(t+3)+1)).trans div
  have label : 2^(7*t)∣alt (partner n) := by
    rw [pow_add] at room
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2^18)
    rw [val]
    exact dvd_mul_of_dvd_right room _
  obtain ⟨walk,cost⟩ := visitor label
  let v := (collatzStep^[12*t]) (partner n)
  have common : 2^(7*(t+3))*(81*alt v)=2^(7*(t+3))*(8*code x) := by
    calc
      _ = 8*81*(2^18*(2^(7*t)*alt v)) := by rw [Nat.mul_add 7];ring
      _ = 8*81*(243^t*(2^18*alt (partner n))) := by
        unfold v;rw [walk];ring
      _ = 8*(243^(t+3)*code n) := by rw [val,pow_add 243];ring
      _ = _ := by rw [←scale chain];ring
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) common
  unfold alt code at eq
  exact ⟨pos,lt,(by omega : 81*v+161=8*x),cost⟩

theorem last_block (line : 81*v+161=8*x) (tag : x%16=5) :
    (collatzStep^[11]) v=(x-5)/16 ∧ oddMoves v 11=4 := by
  have rem : v%128=87 := by
    have eq : 81*v ≡ 81*87 [MOD 128] := by
      change 81*v%128=81*87%128
      omega
    exact eq.cancel_left_of_coprime (by decide)
  have part := path (s:=7) (x:=87) (a:=4) (y:=56) (by decide +kernel) (v/128)
  rw [show 2^7*(v/128)+87=v by omega] at part
  exact ⟨part.1.trans (by omega),part.2⟩

theorem catch_up (chain : Chain n (pairs (t+3)) x) (tag : x%32=21) :
    let p := partner n
    0<p ∧ p<n ∧ (collatzStep^[12*t+12]) p=(3*x+1)/16 ∧
    oddMoves p (12*t+12)=5*t+5 := by
  obtain ⟨pos,lt,eq,price⟩ := match_scale chain
  obtain ⟨go,fee⟩ := last_block eq (by omega)
  have before : (collatzStep^[12*t+11]) (partner n)=(x-5)/16 ∧
      oddMoves (partner n) (12*t+11)=5*t+4 := by
    rw [oddMoves_add,price,fee,Nat.add_comm (12*t),Function.iterate_add_apply,go]
    exact ⟨rfl,rfl⟩
  dsimp only
  rw [show 12*t+12=12*t+11+1 by omega,Function.iterate_succ_apply',oddMoves,
    before.1,before.2,collatzStep,if_neg (by rw [Nat.even_iff];omega),oddUpdate,if_neg (by omega)]
  exact ⟨pos,lt,by omega,by omega⟩

end CollatzMarks.Beyond
