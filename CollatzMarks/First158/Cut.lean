import CollatzMarks.First158.Back
import CollatzMarks.ClockGap.Release

/-! Return from the opposing clock to ordinary steps. The reduction
allows just the previously excluded top and side entrances. -/
namespace CollatzMarks.First158
open ClockGap Thin Entrance
open private count_le from CollatzMarks.Window
variable {p t s r v b k : ℕ}

def Narrow (r s p : ℕ) :=
  ∀ {t e y : ℕ}, (shortcut^[t]) p=y → 3^(r+1)∣2^s*y+1 →
    odds t p+e=t → e≤s+7 →
    (odds t p≤r → r+2*e<odds t p+2*s) →
    ∃ i, ((shortcut^[i]) p=2^s*y ∧ odds i p=odds t p) ∨
      (3*((shortcut^[i]) p)+2=2^s*y ∧ odds i p+1=odds t p)

theorem top_div (path : 2^r∣Side.turn t+1) (dst : Side.high r t=2^s*v) :
    3^(r+1)∣2^s*v+1 := by
  have high := Side.height path
  rw [dst] at high
  have tri : 3∣Side.turn t+1 := by unfold Side.turn;omega
  have paid := Nat.mul_dvd_mul_left (3^r) tri
  rw [←pow_succ,←high] at paid
  exact (((by decide : Nat.Coprime 3 2).pow_left (r+1)).pow_right r).dvd_of_dvd_mul_left paid

theorem excluded (path : 2^r∣Side.turn t+1) (long : s+11≤r) (rule : Narrow r s p)
    (dst : Side.high r t=2^s*v)
    (lt : p<Side.home t) (mark : p%12=5) (hit : (shortcut^[b]) p=v)
    (cheap : odds b p≤r+14) : False := by
  have high := Side.height path
  have e := Nat.add_sub_of_le (show odds b p≤b from count_le ..)
  have norm := (Side.scaled e).2
  rw [hit] at norm
  have grow : 3^r*(Side.turn t+1)≤2^(r+s)*(v+1) := by
    rw [←high,dst,pow_add,Nat.mul_assoc,Nat.mul_succ (2^s)]
    exact Nat.mul_le_mul_left _ (by have := Nat.two_pow_pos s;omega)
  have rise : 2^r≤Side.turn t+1 := Nat.le_of_dvd (Nat.succ_pos _) path
  have gap : 8*p<5*(Side.turn t+1) := by unfold Side.home at lt;unfold Side.turn;omega
  have bound := expensive (k:=0) cheap long rise gap grow
    (by rw [e];exact norm :
      2^(odds b p+(b-odds b p))*(v+1)≤3^odds b p*(p+2^(b-odds b p)))
  have small : b-odds b p≤s+7 := few_even (k:=0) cheap bound
  have param : 32*(Side.turn t+1)=675807+6561*Side.input t := by
    unfold Side.turn Side.input;ring
  have low : p<13181+128*Side.input t := by unfold Side.home at lt;unfold Side.input;omega
  have div : 3^(6+1)∣Side.input t := by unfold Side.input;omega
  obtain ⟨m,⟨go,fee⟩|⟨go,fee⟩⟩ :=
    rule hit (top_div path dst) e small (fun h => too_low h bound)
  · have top : (shortcut^[r]) (Side.turn t)=(shortcut^[m]) p :=
      (Side.price_point path).1.symm.trans (dst.trans go.symm)
    exact Side.no_visit param path low mark top (by omega) div
  have bal : 3*(2^r*((shortcut^[m]) p+1))=3^r*(Side.turn t+1) := by
    rw [Nat.mul_left_comm,show 3*((shortcut^[m]) p+1)=Side.high r t+1 by omega,high]
  exact Side.no_entrance param path (by omega) bal low mark rfl (by omega) div

theorem silence (seg : segmentAt r s t) (long : s+11≤r) (even : Even s)
    (lt : p<Side.home t) (mark : p%12=5) (rule : Narrow r s p) :
    ¬Seen p (Side.home t) 6 (whenAt r s) := by
  obtain ⟨dst,cost⟩ := fall_at seg
  have y := top_div seg.1 dst
  have mod : (collatzStep^[whenAt r s]) (Side.home t)%3≠1 := by
    have div := (pow_dvd_pow 3 (by omega : 1≤r+1)).trans y
    have unit : 2^s ≡ 1 [MOD 3] := by
      obtain ⟨m,hm⟩ := even
      rw [hm,←Nat.two_mul,pow_mul]
      simpa only [one_pow] using (by decide : (2:ℕ)^2 ≡ 1 [MOD 3]).pow m
    have same := unit.mul_right ((collatzStep^[whenAt r s]) (Side.home t))
    rw [one_mul] at same
    unfold Nat.ModEq at same;omega
  rw [at_last,cost]
  rintro ⟨j,go,le⟩
  obtain ⟨a,price,hit⟩ := AfterTurn.finish mod go
  change a+odds a p=j at price
  rw [←price,(Incoming.profile_bill ..).1] at le
  exact excluded seg.1 long rule dst lt mark hit (by omega)

end CollatzMarks.First158
