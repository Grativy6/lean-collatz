import CollatzMarks.PairMap.Line
import Mathlib.Data.Finset.Max

/-! A window asks for one convergent member. To carry such a witness
backwards, every possible position in the smaller window must be served,
but the sending positions and the clocks may repeat. -/
namespace CollatzMarks.IntervalMap
open Reverse

def Loop (n : ℕ) := n=1 ∨ n=2 ∨ n=4

instance (n : ℕ) : Decidable (Loop n) := by unfold Loop; infer_instance

/-- Zero on the terminal loop. The half-unit correction makes the
multiplier estimate strict both at odd states and at even states. -/
def value (n : ℕ) := if Loop n then 0 else 2*n-1

def weight (b n : ℕ) := 8^(b-oddMoves n b)*value ((collatzStep^[b]) n)

variable {n b i j : ℕ}

theorem step_pos (pos : 0<n) : 0<collatzStep n := by
  simp only [collatzStep,Nat.even_iff]
  split <;> omega

theorem iter_pos (pos : 0<n) (i : ℕ) : 0<(collatzStep^[i]) n := by
  induction i with
  | zero => exact pos
  | succ i ih => rw [Function.iterate_succ_apply'];exact step_pos ih

theorem Loop.step (ok : Loop n) : Loop (collatzStep n) := by
  rcases ok with rfl|rfl|rfl <;> decide

theorem Loop.iter (ok : Loop n) (i : ℕ) : Loop ((collatzStep^[i]) n) := by
  induction i with
  | zero => exact ok
  | succ i ih => rw [Function.iterate_succ_apply'];exact ih.step

theorem Loop.done (ok : Loop n) : ReachesOne n := by
  rcases ok with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,by decide⟩
  · exact ⟨2,by decide⟩

theorem weight_pos (pos : 0<n) : 0<weight b n ↔ ¬Loop ((collatzStep^[b]) n) := by
  have := iter_pos pos b
  unfold weight value
  split
  · simp_all
  exact iff_of_true (Nat.mul_pos (by positivity) (by omega)) (by assumption)

private theorem strict (pos : 0<n) (out : ¬Loop n) :
    2*value (collatzStep n)<8^(oddUpdate n)*value n := by
  have step : value (collatzStep n)≤2*collatzStep n-1 := by unfold value;split <;> omega
  rw [show value n=2*n-1 from if_neg out]
  unfold Loop at out
  simp only [collatzStep,Nat.even_iff] at step ⊢
  by_cases even : n%2=0 <;> simp [oddUpdate,even] at step ⊢ <;> omega

theorem spent (pos : 0<n) (time : 0 < i) (out : ¬Loop ((collatzStep^[i]) n)) :
    2^i*value ((collatzStep^[i]) n) < 8^(oddMoves n i)*value n := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at out ⊢
    have prev : ¬Loop ((collatzStep^[i]) n) := fun ok => out ok.step
    have h := strict (iter_pos pos i) prev
    have paid : 2^i*value ((collatzStep^[i]) n) ≤ 8^(oddMoves n i)*value n := by
      rcases i with _|i
      · exact le_rfl
      exact (ih (by omega) prev).le
    rw [pow_succ,Nat.mul_assoc,oddMoves,pow_add,Nat.mul_comm (8^_),Nat.mul_assoc (8^_)]
    exact (Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos i)).trans_le
      (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ paid)

/-- If the second endpoint has yet to enter the loop, a jump of 3d
ordinary steps with the d-odd rate correction strictly lowers weight. -/
theorem decreases {x y d : ℕ} (pos : 0<x) (jump : 0<d)
    (same : (collatzStep^[b+3*d]) x=(collatzStep^[b]) y)
    (count : oddMoves x (b+3*d)=oddMoves y b+d)
    (out : ¬Loop ((collatzStep^[b]) y)) : weight b y<weight b x := by
  let z := (collatzStep^[b]) x
  rw [Nat.add_comm,Function.iterate_add_apply] at same
  rw [oddMoves_add] at count
  have loss := spent (iter_pos pos b) (by omega : 0<3*d) (by rw [same];exact out)
  rw [same,pow_mul,show (2:ℕ)^3=8 by decide] at loss
  have lx := Mirror.moves_le x b
  have ly := Mirror.moves_le y b
  have shift : b-oddMoves y b + oddMoves z (3*d)=d+(b-oddMoves x b) := by unfold z;omega
  have lt := Nat.mul_lt_mul_of_pos_left loss (show 0<8^(b-oddMoves y b) by positivity)
  rw [Nat.mul_left_comm,←Nat.mul_assoc (8^(b-oddMoves y b)) (8^_),←pow_add,shift,pow_add,
    Nat.mul_assoc] at lt
  exact lt_of_mul_lt_mul_left' lt

end CollatzMarks.IntervalMap
