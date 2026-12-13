import CollatzMarks.Full158.Peel

/-! No new smaller checkpoint can join anywhere along the rise
with up to twelve extra odd updates. Preserve the visitor and its
allowance when returning to ordinary step twenty. -/
namespace CollatzMarks.Full158
open Thin Reverse Entrance
variable {t d r p y j : ℕ}

theorem top (rise : 2^r ∣ Side.turn t+1) (lt : p < Side.home t)
    (mark : p%12=5) (dl : d ≤ 12) (hit : AtCost p (Side.high r t) (r+8+d)) :
    Seen p (Side.home t) d 20 := by
  have row : Level t 0 r (Side.high r t) := Side.height rise
  obtain ⟨z,base,visit⟩ := down row (by decide) lt mark dl hit
  have eq : z=Side.turn t := by simpa [Level] using base
  rw [at_last,(Side.entry t).1,(Side.entry t).2,←eq]
  exact visit

theorem side (rise : 2^r ∣ Side.turn t+1) (long : 3 ≤ r) (lt : p < Side.home t)
    (mark : p%12=5) (dl : d ≤ 12) (eq : 3*y+2=Side.high r t) :
    ¬AtCost p y (r+7+d) := by
  intro hit
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  have row : Level t 1 j y := by
    have h := Side.height rise
    rw [←eq,show 3*y+2+1=3*(y+1) by omega,pow_succ' 3 j,
      Nat.mul_left_comm,Nat.mul_assoc 3] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h
  obtain ⟨z,base,visit⟩ := down row (by decide) lt mark dl hit
  have dv := (pow_dvd_pow 2 long).trans rise
  obtain ⟨q,home,val⟩ := lines (a:=2) base dv (by decide)
  rw [home] at lt
  rw [val] at visit
  obtain ⟨i,h,b⟩ := visit
  exact Side.priceTree_ok side_base lt mark ⟨i,h,by omega⟩

theorem climb (rise : 2^r ∣ Side.turn t+1) (lt : p < Side.home t)
    (mark : p%12=5) (dl : d ≤ 12) :
    Seen p (Side.home t) d (20+2*r) ↔ Seen p (Side.home t) d 20 := by
  refine ⟨?_,fun h => h.extend (by omega)⟩
  rw [at_last,(Side.price_point rise).2,Nat.add_comm 8]
  exact top rise lt mark dl

theorem through_rise (rise : 2^r ∣ Side.turn t+1) (dl : d ≤ 11) :
    Side.By t d (20+2*r) ↔ d=11 ∧ (t%243=53 ∨ t%243=150) := by
  have eq : Side.By t d (20+2*r) ↔ Side.By t d 20 := by
    constructor
    · rintro ⟨q,small,mark,hit⟩
      exact ⟨q,small,mark,(climb rise small mark (by omega : d ≤ 12)).mp hit⟩
    exact ClockGap.by_later (by omega)
  rw [eq,Allowance.early dl le_rfl]
  simp

end CollatzMarks.Full158
