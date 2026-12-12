import CollatzMarks.Guards.Guard

/-! Push the requested final weights backwards along both parity choices.
The table holds one row per possible odd count and four live columns.
The rejection state has permanent weight zero. -/
namespace CollatzMarks.Guards

open Mode Thin Finset
open private residue_odds next_counts from CollatzMarks.GateCount
open private odds_next from CollatzMarks.Thin
open private count_le from CollatzMarks.Window

private theorem same_score {d x y : ℕ} (same : x ≡ y [MOD 2^d]) : odds d x=odds d y := by
  rw [←residue_odds d x,←residue_odds d y]
  exact congrArg (odds d) same

theorem read_equal (q : ℕ) {d x y : ℕ} (eq : x ≡ y [MOD 2^d]) : read q x d=read q y d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have prior := eq.of_dvd (pow_dvd_pow 2 (show d≤d+1 by omega))
    have bit := same_score eq
    rw [odds_next,odds_next,same_score prior] at bit
    rw [read,read,same_score prior,Nat.add_left_cancel bit,ih prior]

private theorem branches (t x : ℕ) :
    let a := oddUpdate ((shortcut^[t]) x)
    let b := oddUpdate ((shortcut^[t]) (2^t+x))
    (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by
  have same : 2^t+x ≡ x [MOD 2^t] := by
    rw [Nat.add_comm]
    simpa only [Nat.mul_one] using (show x+2^t*1 ≡ x [MOD 2^t] from Nat.add_mul_mod_self_left _ _ _)
  have both := next_counts t x
  rw [odds_next,odds_next,same_score same] at both
  dsimp only
  omega

structure Row where
  normal : ℕ
  holding : ℕ
  testing : ℕ
  waiting : ℕ
deriving Repr

def Row.get (v : Row) : Mode → ℕ
  | free => v.normal
  | carry => v.holding
  | check => v.testing
  | odd => v.waiting
  | out => 0

def lookup (w : List Row) (k : ℕ) := w[k]?.getD ⟨0,0,0,0⟩

def contribution (q t k : ℕ) (left right : Row) (m : Mode) :=
  left.get (step q t k 0 m) + right.get (step q t k 1 m)

def previous (q t k : ℕ) (left right : Row) : Row :=
  let atMode := contribution q t k left right
  ⟨atMode free,atMode carry,atMode check,atMode odd⟩

private theorem previous_get (q t k : ℕ) (left right : Row) (m : Mode) :
    (previous q t k left right).get m=contribution q t k left right m := by
  cases m <;> rfl

/-- Form one row per adjacent pair. The two successor scores are k and k+1.
Drop the head once per pair so the checker never rescans a long prefix. -/
def pull (q t : ℕ) : ℕ → ℕ → List Row → List Row
  | 0, _, _ => []
  | r+1, k, w =>
    previous q t k (lookup w 0) (lookup w 1) :: pull q t r (k+1) w.tail

private theorem lookup_pull (q t r k : ℕ) (w : List Row) {i : ℕ} (lt : i<r) :
    lookup (pull q t r k w) i =
      previous q t (k+i) (lookup w i) (lookup w (i+1)) := by
  induction r generalizing k w i with
  | zero => omega
  | succ r ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h := ih (k+1) w.tail (i:=i) (by omega)
      rw [show k+1+i=k+(i+1) by omega] at h
      cases w <;> exact h

def evaluate (q t x : ℕ) (w : List Row) := (lookup w (odds t x)).get (read q x t)

private theorem pair (q t x : ℕ) (w : List Row) :
    evaluate q (t+1) x w+evaluate q (t+1) (2^t+x) w =
      (previous q t (odds t x) (lookup w (odds t x)) (lookup w (odds t x+1))).get (read q x t) := by
  have eq : 2^t+x ≡ x [MOD 2^t] := by
    rw [Nat.add_comm]
    simpa only [Nat.mul_one] using (show x+2^t*1 ≡ x [MOD 2^t] from Nat.add_mul_mod_self_left _ _ _)
  rw [evaluate,evaluate,read,read,odds_next,odds_next (n:=2^t+x),same_score eq,read_equal q eq,
    previous_get,contribution]
  rcases branches t x with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · rfl
  · exact Nat.add_comm _ _

def total (q : ℕ) : ℕ → List Row → ℕ
  | 0,w => (lookup w 0).normal
  | t+1,w => total q t (pull q t (t+1) 0 w)

theorem total_eq (q t : ℕ) (w : List Row) :
    total q t w=∑ x ∈ range (2^t), evaluate q t x w := by
  induction t generalizing w with
  | zero => rw [total,pow_zero,sum_range_one];rfl
  | succ t ih =>
    rw [total,ih,pow_succ 2 t,Nat.mul_two,sum_range_add,←sum_add_distrib]
    refine sum_congr rfl ?_
    intro x _
    have small : odds t x<t+1 := Nat.lt_succ_of_le (count_le _ _)
    rw [pair,evaluate,lookup_pull q t _ _ _ small,Nat.zero_add]

def accepted (q d : ℕ) := (range (2^d)).filter fun x ↦ read q x d≠out

def count (q d : ℕ) := total q d (List.replicate (d+1) ⟨1,1,1,1⟩)

theorem accepted_count (q d : ℕ) : (accepted q d).card=count q d := by
  rw [accepted,card_filter,count,total_eq]
  refine sum_congr rfl ?_
  intro x _
  have small : odds d x<d+1 := Nat.lt_succ_of_le (count_le _ _)
  rw [evaluate,lookup,List.getElem?_replicate,if_pos small]
  cases read q x d <;> rfl

end CollatzMarks.Guards
