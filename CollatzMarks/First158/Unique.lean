import CollatzMarks.First158.Screen

/-! The complete 80-step pullback ends in a single possible
visitor, with a single clock and exact odd count. -/
namespace CollatzMarks.First158
open ClockGap Thin Reverse
open private count_le from CollatzMarks.Window
variable {p t v b : ℕ}

private theorem cheap (path : 2^158∣Side.turn t+1)
    (dst : Side.high 158 t=2^80*v)
    (lt : p<Side.home t) (hit : (shortcut^[b]) p=v)
    (cost : odds b p≤172) : Fits b p := by
  have e := Nat.add_sub_of_le (show odds b p≤b from count_le ..)
  have norm := (Side.scaled e).2
  rw [hit] at norm
  have grow : 3^158*(Side.turn t+1)≤2^(158+80)*(v+1) := by
    rw [←Side.height path,dst,pow_add,Nat.mul_assoc,Nat.mul_succ (2^80)]
    exact Nat.mul_le_mul_left _ (by omega)
  have rise : 2^158≤Side.turn t+1 := Nat.le_of_dvd (Nat.succ_pos _) path
  have gap : 8*p<5*(Side.turn t+1) := by clear * - lt;unfold Side.home at lt;unfold Side.turn;omega
  exact expensive (r:=158) (s:=80) (k:=0) cost (by decide) rise gap grow
    (by rw [e];exact norm : 2^(odds b p+(b-odds b p))*(v+1)≤3^odds b p*(p+2^(b-odds b p)))

private theorem from_top (path : 2^158∣Side.turn t+1)
    (dst : Side.high 158 t=2^80*v) (lt : p<Side.home t) (mark : p%12=5)
    (cost : odds b p≤172) : ¬Old p b v := by
  have param : 32*(Side.turn t+1)=675807+6561*Side.input t := by unfold Side.turn Side.input;ring
  have low : p<13181+128*Side.input t := by clear * - lt;unfold Side.home at lt;unfold Side.input;omega
  have div : 3^(6+1)∣Side.input t := by clear * - t;unfold Side.input;omega
  rintro ⟨m,⟨go,fee⟩|⟨go,fee⟩⟩
  · have top : (shortcut^[158]) (Side.turn t)=(shortcut^[m]) p :=
      (Side.price_point path).1.symm.trans (dst.trans go.symm)
    exact Side.no_visit param path low mark top (fee.trans_le cost) div
  have bal : 3*(2^158*((shortcut^[m]) p+1))=3^158*(Side.turn t+1) := by
    have both : 3*((shortcut^[m]) p+1)=Side.high 158 t+1 := by
      rw [dst,←go];ring
    rw [Nat.mul_left_comm,both,Side.height path]
  exact Side.no_entrance param path (by decide) bal low mark rfl (by clear * - fee cost;omega) div

theorem compressed (path : 2^158∣Side.turn t+1)
    (dst : Side.high 158 t=2^80*v) (lt : p<Side.home t) (mark : p%12=5)
    (hit : (shortcut^[b]) p=v) (cost : odds b p≤172) :
    p=visitor t ∧ b=259 ∧ odds b p=172 := by
  have bal := Side.height path
  rw [dst] at bal
  have h := alternatives mark hit (top_div path dst) cost (cheap path dst lt hit cost) bal
  exact identify lt mark (h.resolve_left (from_top path dst lt mark cost))

theorem ordinary_at (path : 2^158∣Side.turn t+1) (dst : Side.high 158 t=2^80*v)
    (lt : p<Side.home t) (mark : p%12=5)
    (hit : (collatzStep^[b]) p=v) (cost : oddMoves p b≤172) :
    p=visitor t ∧ b=431 ∧ oddMoves p b=172 := by
  have rem : v%3≠1 := by
    have tri := (pow_dvd_pow 3 (by decide : 1≤159)).trans (top_div path dst)
    have small : 3∣2^80*v+1 := tri
    have m : 2^80*v ≡ v [MOD 3] :=
      ((by decide : 2^80 ≡ 1 [MOD 3]).mul_right v).trans (by rw [one_mul])
    have zero : (v+1)%3=0 := ((m.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr small))
    clear * - zero;omega
  obtain ⟨j,len,go⟩ := AfterTurn.finish rem hit
  change j+odds j p=b at len
  have bill := (Incoming.profile_bill j p).1
  rw [len] at bill
  obtain ⟨same,time,price⟩ := compressed path dst lt mark go (bill.symm.trans_le cost)
  refine ⟨same,?_,bill.trans price⟩
  rw [←len,price,time]

end CollatzMarks.First158
