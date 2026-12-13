import CollatzMarks.Across.Pack

/-! Split a natural interval into its three low-digit classes. -/
namespace CollatzMarks.Across.Tree
open Finset
variable {r k n : ℕ}

theorem next_read (t : Tree) (small : r < 3) (x : ℕ) :
    (next t r).read x = t.read (r+3*x) := by
  cases t with
  | none | all => simp [next,read]
  | node a b c =>
    rw [next,split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,
      Nat.add_mul_div_left _ _ (by decide : 0 < 3),Nat.div_eq_of_lt small,Nat.zero_add]

private theorem triples (m : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (3*m), f i) =
      (∑ i ∈ range m, f (0+3*i)) + (∑ i ∈ range m, f (1+3*i)) +
      ∑ i ∈ range m, f (2+3*i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,show 3*m+3=3*m+1+1+1 by omega,
        sum_range_succ,sum_range_succ,sum_range_succ,ih,
        sum_range_succ,sum_range_succ,sum_range_succ]
    rw [show 1+3*m=3*m+1 by omega,show 2+3*m=3*m+1+1 by omega,Nat.zero_add]
    rw [show 3*m+1+1=3*m+2 by omega]
    omega

theorem count_sum (k : ℕ) (t : Tree) :
    count k t = ∑ i ∈ range (3^k), (t.read i).toNat := by
  induction k generalizing t with
  | zero => rw [count,pow_zero,sum_range_one]; cases t.read 0 <;> rfl
  | succ k ih =>
    cases t with
    | none => simp [read,count]
    | all => simp [read,count]
    | node a b c =>
      have pieces (r : ℕ) (small : r<3) :
          (∑ i ∈ range (3^k), ((node a b c).read (r+3*i)).toNat) =
            count k (next (node a b c) r) := by
        simp_rw [←next_read _ small]; exact (ih _).symm
      rw [pow_succ',triples,pieces 0 (by decide),pieces 1 (by decide),pieces 2 (by decide)]
      rfl

theorem bound (k : ℕ) (t : Tree) : count k t ≤ 3^k := by
  rw [count_sum]
  exact (sum_le_sum (g:=fun _ => 1) (fun i _ => by cases t.read i <;> decide)).trans
    (by simp)

def skip : ℕ → Tree → ℕ → Tree
  | 0, t, _ => t
  | k+1, t, c => skip k (next t (c%3)) (c/3)

theorem decoded (t : Tree) (small : n < 3^k) (u : ℕ) :
    (skip k t n).read u = t.read (n+3^k*u) := by
  induction k generalizing n t with
  | zero =>
    have eq : n=0 := by rw [pow_zero] at small;omega
    simp [skip,eq]
  | succ k ih =>
    rw [pow_succ'] at small
    have low : n/3 < 3^k := by omega
    rw [skip,ih _ low,next_read _ (Nat.mod_lt _ (by decide))]
    rw [pow_succ',Nat.mul_add,←Nat.add_assoc,Nat.mod_add_div,Nat.mul_assoc]

end CollatzMarks.Across.Tree
