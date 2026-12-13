import CollatzMarks.Side.Projection
import CollatzMarks.Mixed.Substitute
import CollatzMarks.ExitBudget.Carry

/-! The two first children of 852989 are radically different.
The odd child has a short return. On the even child, any visit
by the indicated time has to pay for the ternary divisibility
of the parameter, even with unlimited halvings. -/
namespace CollatzMarks.Side
open Thin Reverse Entrance
open private growth from CollatzMarks.Window
variable {t r k p x : ℕ}

def home (t : ℕ) := 852989+8957952*t
def input (t : ℕ) := 6561+69984*t
def turn (t : ℕ) := 1366328+14348907*t

theorem even_index (t : ℕ) : home t=start 852989 (2*t) := by unfold home start;ring

theorem odd_index (q : ℕ) :
    let n := start 852989 (2*q+1)
    let p := 3744809+6291456*q
    let x := 25622345+43046721*q
    p<n ∧ p%12=5 ∧ (collatzStep^[21]) n=x ∧ (collatzStep^[36]) p=x := by
  have left := ordinary_profile 12 (2187*q) 5331965
  have right := ordinary_profile 21 (3*q) 3744809
  rw [show shortcutProfile 12 5331965=(9,25622345) by decide +kernel] at left
  rw [show shortcutProfile 21 3744809=(15,25622345) by decide +kernel] at right
  refine ⟨by unfold start;omega,by omega,?_,?_⟩
  · rw [show start 852989 (2*q+1)=2^12*(2187*q)+5331965 by unfold start;ring]
    exact left.trans (by dsimp;ring)
  rw [show 3744809+6291456*q=2^21*(3*q)+3744809 by ring]
  exact right.trans (by dsimp;ring)

theorem entry (t : ℕ) :
    (collatzStep^[20]) (home t)=turn t ∧ oddMoves (home t) 20=8 := by
  have h := path (s:=12) (x:=852989) (a:=8) (y:=1366328) (by decide +kernel) (2187*t)
  rw [show 2^12*(2187*t)+852989=home t by unfold home;ring,
    show 3^8*(2187*t)+1366328=turn t by unfold turn;ring] at h
  exact h

theorem price_point (rise : 2^r∣turn t+1) :
    (collatzStep^[20+2*r]) (home t)=(shortcut^[r]) (turn t) ∧
      oddMoves (home t) (20+2*r)=8+r := by
  obtain ⟨a,b⟩ := entry t
  rw [oddMoves_add,a,b,ExitBudget.rise_count rise,Nat.add_comm 20,Function.iterate_add_apply,a]
  exact ⟨Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r)
    ((Mirror.row rise).trans (growth rise).symm)),rfl⟩

theorem demanded (rise : 2^r∣turn t+1) (div : 3^(k+1)∣input t)
    (lt : p<home t) (mark : p%12=5) : ¬Seen p (home t) k (20+2*r) := by
  obtain ⟨go,cost⟩ := price_point rise
  have rem : (shortcut^[r]) (turn t)%3≠1 := by
    have eq := growth rise
    have dv : 3∣3^r*(turn t+1) := dvd_mul_of_dvd_right (by unfold turn;omega) _
    rw [←eq] at dv
    have := ((by decide : Nat.Coprime 3 2).pow_right r).dvd_of_dvd_mul_left dv
    omega
  rw [at_last,go,cost]
  rintro ⟨j,hit,low⟩
  obtain ⟨b,bill,meet⟩ := AfterTurn.finish rem hit
  change b+odds b p=j at bill
  rw [←bill,(Incoming.profile_bill ..).1] at low
  exact no_visit (by unfold turn input;omega) rise (by unfold home at lt;unfold input;omega)
    mark meet.symm low div

theorem six_free (t : ℕ) (rise : 2^r∣turn t+1) (lt : p<home t) (mark : p%12=5) :
    ¬Seen p (home t) 6 (20+2*r) :=
  demanded rise (by unfold input;omega) lt mark

end CollatzMarks.Side
