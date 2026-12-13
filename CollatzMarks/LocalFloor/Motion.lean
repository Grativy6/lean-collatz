import CollatzMarks.LocalFloor.Price

/-! A shift by one full period leaves all recorded residues and scores
unchanged and reverses the parity of the current value. -/
namespace CollatzMarks.LocalFloor
open Thin
open private odds_next from CollatzMarks.Thin
open private profile_shift profile_end from CollatzMarks.Window
variable {a n k d j : ℕ}

def evenR (r : ℕ) := 14*r%27
def oddR (r : ℕ) := 14*(3*r+1)%27

def period (d : ℕ) := 4478976*2^d

theorem grow (d : ℕ) : period (d+1)=period d+period d := by
  unfold period;rw [pow_succ];ring

theorem gate_shift (a k : ℕ) (le : j≤d) :
    odds (11+j) (period d*k+a)=odds (11+j) a ∧
    digit (11+j) (period d*k+a)=digit (11+j) a := by
  have h : period d*k=2^(11+j)*(2187*(2^(d-j)*k)) := by
    unfold period
    rw [pow_add,show (2:ℕ)^d=2^j*2^(d-j) by rw [←pow_add,Nat.add_sub_of_le le]]
    ring
  unfold odds digit
  rw [h,←profile_end,←profile_end (11+j) a,profile_shift]
  refine ⟨rfl,?_⟩
  exact Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (by decide : 27∣2187) _) _)

theorem gate_even (F : ℕ → ℕ → ℕ) (t n : ℕ) (h : (shortcut^[t]) n%2=0) :
    F (digit (t+1) n) (odds (t+1) n) = F (evenR (digit t n)) (odds t n) := by
  rw [odds_next,oddUpdate,if_pos h,Nat.add_zero,digit,Function.iterate_succ_apply',
    shortcut,if_pos h,evenR,digit]
  congr 1
  omega

theorem gate_odd (F : ℕ → ℕ → ℕ) (t n : ℕ) (h : (shortcut^[t]) n%2≠0) :
    F (digit (t+1) n) (odds (t+1) n) = F (oddR (digit t n)) (odds t n+1) := by
  rw [odds_next,oddUpdate,if_neg h,digit,Function.iterate_succ_apply',
    shortcut,if_neg h,oddR,digit]
  congr 1
  omega

theorem children (F : ℕ → ℕ → ℕ) (d n : ℕ) :
    F (digit (11+d+1) n) (odds (11+d+1) n) +
      F (digit (11+d+1) (period d+n)) (odds (11+d+1) (period d+n)) =
    F (evenR (digit (11+d) n)) (odds (11+d) n) +
      F (oddR (digit (11+d) n)) (odds (11+d) n+1) := by
  have shift := gate_shift n 1 (le_refl d)
  rw [Nat.mul_one] at shift
  have eq : (shortcut^[11+d]) (period d+n) =
      3^odds (11+d) n*2187+(shortcut^[11+d]) n := by
    rw [show period d=2^(11+d)*2187 by unfold period;rw [pow_add];ring,
      ←profile_end,profile_shift,profile_end]
    rfl
  have flip : 3^odds (11+d) n%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  by_cases h : (shortcut^[11+d]) n%2=0
  · rw [gate_even F _ _ h,gate_odd F (11+d) (period d+n) (by rw [eq];omega),shift.1,shift.2]
  rw [gate_odd F _ _ h,gate_even F (11+d) (period d+n) (by rw [eq];omega),shift.1,shift.2,Nat.add_comm]

end CollatzMarks.LocalFloor
