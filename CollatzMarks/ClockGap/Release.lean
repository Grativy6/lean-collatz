import CollatzMarks.ClockGap.Summary

/-! Forget the unused end of a scheduled fall. Only the prefix
through the queried halving and the parity at that point matter. -/
namespace CollatzMarks.ClockGap
open Side
open Reverse (oddMoves)
variable {r s t v k : ℕ}

def segmentAt (r s t : ℕ) := 2^r∣turn t+1 ∧ 2^s∣high r t

theorem binary (r s t : ℕ) :
    segmentAt r s t ↔ 3^r*(turn t+1) ≡ 2^r [MOD 2^(r+s)] := by
  constructor
  · rintro ⟨rise,drop⟩
    rw [←height rise,pow_add,Nat.mul_succ]
    exact Nat.add_modEq_right_iff.mpr (Nat.mul_dvd_mul_left _ drop)
  intro h
  have low := h.of_dvd (pow_dvd_pow _ (show r≤r+s by omega))
  have dv := Nat.modEq_zero_iff_dvd.mp (low.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have rise := (((by decide : Nat.Coprime 2 3).pow_left r).pow_right r).dvd_of_dvd_mul_left dv
  rw [←height rise,pow_add,Nat.mul_succ] at h
  exact ⟨rise,Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) (Nat.add_modEq_right_iff.mp h)⟩

theorem cylinder (known : segmentAt r s t) :
    segmentAt r s v ↔ v ≡ t [MOD 2^(r+s)] := by
  have origin := (binary ..).mp known
  rw [binary]
  have c := ((by decide : Nat.Coprime 2 3).pow_left (r+s)).pow_right r
  have u := (by decide : Nat.Coprime 2 14348907).pow_left (r+s)
  constructor
  · intro dst
    have eq := ((dst.trans origin.symm).cancel_left_of_coprime c).add_right_cancel' 1
    unfold turn at eq
    exact (eq.add_left_cancel' _).cancel_left_of_coprime u
  intro eq
  exact ((((eq.mul_left 14348907).add_left 1366328).add_right 1).mul_left (3^r)).trans origin

theorem restrict (pick : selected r k t) (room : s≤width r) : segmentAt r s t :=
  ⟨run pick,(pow_dvd_pow _ room).trans ⟨_,(shape pick).1⟩⟩

theorem fall_at (seg : segmentAt r s t) :
    high r t=2^s*((collatzStep^[whenAt r s]) (home t)) ∧
    oddMoves (home t) (whenAt r s)=8+r := by
  obtain ⟨rise,z,eq⟩ := seg
  have top : (collatzStep^[20+2*r]) (home t)=2^s*z := eq
  rw [whenAt,Reverse.oddMoves_add,(price_point rise).2,top,Reverse.oddMoves_halves,
    Nat.add_comm (20+2*r),Function.iterate_add_apply,top,halve_pow,Nat.add_zero]
  exact ⟨eq,rfl⟩

theorem local_difference (seg : segmentAt r s t) (long : 3≤r) :
    difference r=2^(r+s)*(collatzStep^[whenAt r s]) (home t)-
      3^(r-3+1)*(9*(turn t+1)-7) := by
  have eq := height seg.1
  rw [(fall_at seg).1,Nat.mul_succ (2^r),←Nat.mul_assoc,←pow_add] at eq
  have h : 3^r*(turn t+1)=3^(r-2)*(9*(turn t+1)) := by
    rw [←Nat.mul_assoc,show 3^(r-2)*9=3^r by
      rw [show (9:ℕ)=3^2 by decide,←pow_add,Nat.sub_add_cancel (by omega)]]
  rw [h] at eq
  rw [show r-3+1=r-2 by omega,Nat.mul_sub,Nat.mul_comm (3^_) 7]
  have inc := Nat.mul_le_mul_left (3^(r-2)) (show 7≤9*(turn t+1) by omega)
  rw [Nat.mul_comm _ 7] at inc
  unfold difference
  omega

end CollatzMarks.ClockGap
