import CollatzMarks.ClockGap.Collapse

/-! The clock exclusion extends into a growing block of halvings.
The allowance is measured in extra odd updates. There is no limit
on ordinary ticks on the partner's side. -/
namespace CollatzMarks.ClockGap
open Thin Reverse Entrance
variable {t r k s p : ℕ}

theorem falling (pick : Side.selected r k t) (le : s≤Side.width r) :
    Side.high r t=2^s*((collatzStep^[20+2*r+s]) (Side.home t)) ∧
    oddMoves (Side.home t) (20+2*r+s)=8+r := by
  have dv : 2^s∣Side.high r t :=
    (pow_dvd_pow 2 le).trans ⟨_,(Side.shape pick).1⟩
  obtain ⟨z,eq⟩ := dv
  have turn : (collatzStep^[20+2*r]) (Side.home t)=2^s*z := eq
  rw [oddMoves_add,(Side.price_point (Side.run pick)).2,Nat.add_comm (20+2*r),
    Function.iterate_add_apply,turn,halve_pow,oddMoves_halves,Nat.add_zero]
  exact ⟨eq,rfl⟩

private theorem no_cheap (pick : Side.selected r k t) (long : 3*s+2*k+8≤r)
    (steps : 2≤s) (small : p<Side.home t) (mark : p%12=5)
    {j v : ℕ} (dst : Side.high r t=2^s*v) (meet : (shortcut^[j]) p=v)
    (cost : odds j p≤8+r+(6+k)) : False := by
  have path := Side.run pick
  have high := Side.height path
  have div : 3^(r+1)∣2^s*v+1 := by
    have extra : 3∣Side.turn t+1 := by unfold Side.turn;omega
    rw [dst] at high
    have paid := Nat.mul_dvd_mul_left (3^r) extra
    rw [←pow_succ,←high] at paid
    exact (((by decide : Nat.Coprime 3 2).pow_left _).pow_right r).dvd_of_dvd_mul_left paid
  have height : 3^r*(Side.turn t+1)≤2^(r+s)*(v+1) := by
    rw [←high,dst,pow_add,Nat.mul_assoc,Nat.mul_succ (2^s)]
    exact Nat.mul_le_mul_left _ (by have := Nat.two_pow_pos s;omega)
  have rise : 2^r≤Side.turn t+1 := Nat.le_of_dvd (Nat.succ_pos _) path
  have gap : 8*p<5*(Side.turn t+1) := by unfold Side.home at small;unfold Side.turn;omega
  have param : 32*(Side.turn t+1)=675807+6561*Side.input t := by
    unfold Side.turn Side.input;ring
  have lt : p<13181+128*Side.input t := by unfold Side.home at small;unfold Side.input;omega
  obtain ⟨m,⟨go,fee⟩|⟨go,fee⟩⟩ := routes (by omega) long steps meet div
    (by omega) rise gap height
  · have top : (shortcut^[r]) (Side.turn t)=(shortcut^[m]) p :=
      (Side.price_point path).1.symm.trans (dst.trans go.symm)
    exact Side.no_visit param path lt mark top (by omega) (Side.cost_free pick)
  have bal : 3*(2^r*((shortcut^[m]) p+1))=3^r*(Side.turn t+1) := by
    rw [Nat.mul_left_comm,show 3*((shortcut^[m]) p+1)=Side.high r t+1 by omega,high]
  exact Side.no_entrance param path (by omega) bal lt mark rfl (by omega) (Side.cost_free pick)

theorem delay (pick : Side.selected r k t) (long : 3*s+2*k+8≤r) (even : Even s)
    (small : p<Side.home t) (mark : p%12=5) :
    ¬Seen p (Side.home t) (6+k) (20+2*r+s) := by
  by_cases first : s≤4
  · exact fun h => Side.missed (by omega) pick small mark (h.extend (by omega))
  obtain ⟨dst,bill⟩ := falling pick (by unfold Side.width;omega : s≤Side.width r)
  have eq : (collatzStep^[20+2*r+s]) (Side.home t)%3≠1 := by
    have three := (Side.top (by omega) pick).2
    have all := (Side.top (by omega) pick).1
    have e : 2^s ≡ 1 [MOD 3] := by
      obtain ⟨m,hm⟩ := even
      rw [hm,←Nat.two_mul,pow_mul]
      simpa only [one_pow] using (by decide : (2:ℕ)^2 ≡ 1 [MOD 3]).pow m
    have hit := e.mul_right ((collatzStep^[20+2*r+s]) (Side.home t))
    rw [←dst,one_mul] at hit
    unfold Nat.ModEq at hit
    omega
  rw [at_last,bill]
  rintro ⟨j,hit,bound⟩
  obtain ⟨a,price,yes⟩ := AfterTurn.finish eq hit
  change a+odds a p=j at price
  rw [←price,(Incoming.profile_bill ..).1] at bound
  exact no_cheap pick long (by omega) small mark dst yes bound

end CollatzMarks.ClockGap
