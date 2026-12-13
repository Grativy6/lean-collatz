import CollatzMarks.ClockGap.Scale

/-! The projected start 9257 gives an affine visitor at every
even index. A coincidence at one point can be accidental. A
second coincidence with the same low bits forces both clocks. -/
namespace CollatzMarks.ClockGap
open Side
open Reverse (oddMoves)
variable {t i j a b : ℕ}

def visitor (t : ℕ) := 599081+6291456*t
def matchAt (t i j : ℕ) :=
  (collatzStep^[i]) (home t)=(collatzStep^[j]) (visitor t)
def persistent (t i j : ℕ) := ∃ step>0, ∀ m, matchAt (t+step*m) i j

theorem from_shadow (t : ℕ) :
    visitor t=9257+2^16*(input t/729) := by unfold visitor input;omega

theorem smaller (t : ℕ) : visitor t<home t ∧ visitor t%12=5 := by
  unfold visitor home;omega

theorem move (t i j m : ℕ) : matchAt (t+2^(i+j)*m) i j ↔
    6^oddMoves (home t) i*(2^j*8957952)*m+(collatzStep^[i]) (home t)=
    6^oddMoves (visitor t) j*(2^i*6291456)*m+(collatzStep^[j]) (visitor t) := by
  rw [matchAt,
    show home (t+2^(i+j)*m)=2^i*((2^j*8957952)*m)+home t by unfold home;rw [pow_add];ring,
    show visitor (t+2^(i+j)*m)=2^j*((2^i*6291456)*m)+visitor t by unfold visitor;rw [pow_add];ring,
    shifted,shifted,Nat.mul_assoc (6^_),Nat.mul_assoc (6^oddMoves (visitor t) j)]

theorem second (hit : matchAt t i j) {m : ℕ} (pos : 0<m)
    (again : matchAt (t+2^(i+j)*m) i j) :
    j=i+15 ∧ oddMoves (visitor t) j=oddMoves (home t) i+6 := by
  rw [move] at again
  unfold matchAt at hit
  rw [hit] at again
  exact slopes.mp (Nat.eq_of_mul_eq_mul_right pos (Nat.add_right_cancel again))

theorem stable_iff (t i j : ℕ) :
    persistent t i j ↔ j=i+15 ∧ together (home t) (visitor t) i := by
  constructor
  · rintro ⟨step,pos,works⟩
    have hit : matchAt t i j := by simpa using works 0
    have again : matchAt (t+2^(i+j)*step) i j := by rw [Nat.mul_comm (2^_)];exact works _
    obtain ⟨rfl,price⟩ := second hit pos again
    exact ⟨rfl,Eq.symm hit,price⟩
  rintro ⟨rfl,go,cost⟩
  refine ⟨_,Nat.two_pow_pos (i+(i+15)),fun m => ?_⟩
  rw [move,go,slopes.mpr ⟨rfl,cost⟩]

theorem actual (t : ℕ) : visitor (family t)=alternate t := by rw [from_shadow,origin]

end CollatzMarks.ClockGap
