import CollatzMarks.MovingCut.Band

/-! A visit to 3n+1 peels back to the visitor's last odd
input. The multiplier test leaves three possible locations. -/
namespace CollatzMarks.MovingCut
open Thin Across Reverse Entrance
variable {b n x p j : ℕ}

def By (n d : ℕ) := ∃ p < n, p%12=5 ∧ Seen p n 12 d

theorem zero (n : ℕ) : By n 0 ↔ Direct n 12 := by
  simp only [By,Across.Direct,at_last,Function.iterate_zero_apply,oddMoves,Nat.zero_add]

theorem first (mark : n%12=5) : By n 1 ↔
    ∃ b x, x%2=1 ∧ 3*x+1=2^b*(3*n+1) ∧ Reach b 0 x := by
  have form : (collatzStep^[1]) n=3*n+1 := by
    rw [Function.iterate_one,collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  have charge : oddMoves n 1=1 := by simp [oddMoves,oddUpdate,show n%2≠0 by omega]
  have band {s y : ℕ} (eq : 3*y+1=2^s*(3*n+1)) : Band n s 0 y := by
    rw [Nat.mul_succ,Nat.mul_left_comm] at eq
    have := Nat.two_pow_pos s
    unfold Band; rw [pow_zero,one_mul,Nat.mul_succ]; omega
  constructor
  · rintro ⟨p,lt,hp,hit⟩
    rw [at_last,form,charge] at hit
    obtain ⟨j,go,bill⟩ := hit
    obtain ⟨s,y,odd,eq,i,reach,price⟩ :=
      Beyond.last_odd (d:=12) (by omega : n≤3*n+1) lt go bill
    obtain ⟨w,there,duration⟩ := Cycle.ordinary_to_short odd reach
    have fee := (Incoming.profile_bill w p).1
    rw [duration] at fee
    exact ⟨s,y,odd,eq,(entry_iff mark (band eq) (by decide)).mp
      ⟨p,lt,hp,w,there,by omega⟩⟩
  rintro ⟨s,y,odd,eq,path⟩
  obtain ⟨p,lt,hp,w,there,price⟩ := (entry_iff mark (band eq) (by decide)).mpr path
  obtain ⟨fee,hit⟩ := Incoming.profile_bill w p
  rw [there] at hit
  let i := w+odds w p+1
  have step : (collatzStep^[i]) p=2^s*(3*n+1) := by
    unfold i
    rw [Function.iterate_succ_apply',hit,collatzStep,if_neg (by rw [Nat.even_iff];omega),eq]
  have cost : oddMoves p i=odds w p+1 := by
    unfold i
    rw [oddMoves,fee,hit,oddUpdate,if_neg (by omega)]
  refine ⟨p,lt,hp,at_last.mpr ⟨i+s,?_,?_⟩⟩
  · rw [form,Nat.add_comm,Function.iterate_add_apply,step,halve_pow]
  rw [oddMoves_add,step,oddMoves_halves,charge,cost];omega

def One (n : ℕ) :=
  Reach 0 0 n ∨ Reach 4 0 (16*n+5) ∨ Reach 6 0 (64*n+21)

theorem one (mark : n%12=5) : By n 1 ↔ One n := by
  rw [first mark,One]
  constructor
  · rintro ⟨s,y,_,eq,yes⟩
    obtain ⟨unit,_,lim⟩ := bounds yes
    have cases : (s=0 ∧ y=n) ∨ (s=4 ∧ y=16*n+5) ∨ (s=6 ∧ y=64*n+21) := by
      clear * - eq unit lim mark
      interval_cases s <;> norm_num at eq ⊢ <;> omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  rintro (hit|hit|hit)
  · exact ⟨0,n,by omega,by simp,hit⟩
  · exact ⟨4,16*n+5,by omega,by omega,hit⟩
  exact ⟨6,64*n+21,by omega,by omega,hit⟩

theorem two (mark : n%12=5) : By n 2 ↔ By n 1 := by
  unfold By
  exact exists_congr fun _ => and_congr_right fun small => and_congr_right fun _ =>
    Entrance.last_even (r:=0) small (by omega)

end CollatzMarks.MovingCut
