import CollatzMarks.ClockGap.Stable

/-! The decision uses only the rise r and the number s of
halvings after it. In particular the higher digits of the start
never have to be read by the test. -/
namespace CollatzMarks.ClockGap
open Side
open Reverse (oddMoves)
variable {t r s k : ℕ}

def whenAt (r s : ℕ) := 20+2*r+s
def difference (r : ℕ) := 7*3^(r-2)-2^r
def reads (r s : ℕ) := scan (r+s) (r-3) (difference r)

theorem entry (t : ℕ) :
    (collatzStep^[37]) (visitor t)=9*(turn t+1)-7 ∧ oddMoves (visitor t) 37=16 := by
  have go := Entrance.path (s:=21) (a:=16) (x:=599081) (y:=12296954)
    (by decide +kernel) (3*t)
  rw [show 2^21*(3*t)+599081=visitor t by unfold visitor;ring,
    show 3^16*(3*t)+12296954=9*(turn t+1)-7 by unfold turn;omega] at go
  exact go

theorem deficit (pick : selected r k t) (long : 3≤r) (le : s≤width r) :
    difference r=2^(r+s)*(collatzStep^[whenAt r s]) (home t)-
      3^(r-3+1)*(9*(turn t+1)-7) := by
  have eq := height (run pick)
  rw [(falling pick le).1,Nat.mul_succ (2^r),←Nat.mul_assoc,←pow_add] at eq
  have h : 2^(r+s)*(collatzStep^[whenAt r s]) (home t)+2^r =
      3^(r-2)*(9*(turn t+1)) := by
    change 2^(r+s)*(collatzStep^[20+2*r+s]) (home t)+_ = _
    rw [←show 3^r*(turn t+1)=3^(r-2)*(9*(turn t+1)) by
      rw [←Nat.mul_assoc,show 3^(r-2)*9=3^r by
        rw [show (9:ℕ)=3^2 by decide,←pow_add,Nat.sub_add_cancel (by omega)]]]
    exact eq
  rw [show r-3+1=r-2 by omega,Nat.mul_sub,Nat.mul_comm (3^_) 7]
  have inc := Nat.mul_le_mul_left (3^(r-2)) (show 7≤9*(turn t+1) by omega)
  rw [Nat.mul_comm _ 7] at inc
  unfold difference
  omega

theorem reading (pick : selected r k t) (long : 3≤r)
    (pos : 0<s) (le : s<width r) :
    reads r s=true ↔ fresh (home t) (visitor t) (whenAt r s) := by
  rw [reads,deficit pick long le.le,exact]
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have h := falling pick (show v≤width r by omega)
  have s := falling pick le.le
  have parity : 2∣(collatzStep^[20+2*r+v.succ]) (home t) := by
    have dv : 2^(v.succ+1) ∣ high r t :=
      (pow_dvd_pow 2 le).trans ⟨_,(shape pick).1⟩
    rw [s.1,pow_succ 2 v.succ] at dv
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) dv
  have prior : (collatzStep^[20+2*r+v]) (home t)=
      2*(collatzStep^[20+2*r+v.succ]) (home t) := by
    have same := h.1.symm.trans s.1
    rw [pow_succ,Nat.mul_assoc] at same
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) same
  exact (cross prior h.2 (Nat.mod_eq_zero_of_dvd parity) (entry t).1 (entry t).2
    (by omega : 20+2*r+v+15=37+(r+v.succ+(r-3))) (by omega)).symm

end CollatzMarks.ClockGap
