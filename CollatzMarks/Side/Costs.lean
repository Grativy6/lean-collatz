import CollatzMarks.Side.Fall
import CollatzMarks.FirstCheckpoint.Tree

/-! Read a bound on odd updates directly on affine lines. A successful
certificate has no time cutoff. Exhausting fuel yields no certificate. -/
namespace CollatzMarks.Side
open Route FirstCheckpoint Entrance Reverse
open private budget_growth weight_le from CollatzMarks.MovingWindow
variable {n x : Line} {p j d q : ℕ}

def far (d : ℕ) (n x : Line) :=
  2*3^d*n.start≤2^d*x.start ∧ 2*3^d*n.stride≤2^d*x.stride
instance : Decidable (far d n x) := by unfold far;infer_instance

def guard (n x : Line) :=
  below n x || (x.stride%12==0 && x.start%12!=5)

def priceTree (n : Line) : ℕ → ℕ → Line → Bool
  | 0,_,_ => false
  | f+1,d,x =>
    guard n x && (divides 3 x || decide (far d n x) ||
      (priceTree n f d (twice x) &&
       (d==0 || (x.stride%6==0 && (x.start%6!=4 || priceTree n f (d-1) (parent x))))))

private theorem distant (test : far d n x) (small : p<n.value q) :
    ¬AtCost p (x.value q) d := by
  rintro ⟨j,hit,cost⟩
  have hi := (budget_growth cost).trans (Nat.mul_le_mul_left _ ((weight_le p).trans small))
  rw [hit] at hi
  have lt : x.value q<2*weight (x.value q) := by unfold weight;split <;> omega
  have low : 2*3^d*n.value q ≤ 2^d*x.value q := by
    unfold Line.value
    rw [Nat.mul_add,Nat.mul_add (2^d),←Nat.mul_assoc,←Nat.mul_assoc (2^d)]
    exact Nat.add_le_add (Nat.mul_le_mul_right q test.2) test.1
  have h := low.trans_lt (Nat.mul_lt_mul_of_pos_left lt (Nat.two_pow_pos d))
  rw [Nat.mul_left_comm (2^d),Nat.mul_assoc] at h
  exact h.not_ge (Nat.mul_le_mul_left _ hi)

theorem priceTree_ok (ok : priceTree n j d x=true) (small : p<n.value q)
    (mark : p%12=5) : ¬AtCost p (x.value q) d := by
  induction j generalizing d x with
  | zero => simp [priceTree] at ok
  | succ j ih =>
    rw [priceTree,Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    have ne : p≠x.value q := by
      have gate := ok.1
      simp only [guard,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at gate
      rcases gate with h|⟨cycle,wrong⟩
      · exact (small.trans_le (read_le h q)).ne
      rintro rfl
      exact wrong ((flag cycle q).symm.trans mark)
    rcases ok.2 with (zero|big)|next
    · rintro ⟨i,hit,_⟩
      have := (trapped (read_div zero q) hit).2
      omega
    · exact distant big small
    rw [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at next
    rintro ⟨i,hit,cost⟩
    cases i with
    | zero => exact ne hit
    | succ i =>
      rw [Function.iterate_succ_apply',collatzStep] at hit
      rw [oddMoves,oddUpdate] at cost
      split at hit
      · next parity =>
        rw [Nat.even_iff] at parity
        exact ih next.1 ⟨i,by rw [read_twice];omega,by omega⟩
      next parity =>
        rw [Nat.even_iff] at parity
        rw [if_neg parity] at cost
        have more := next.2.resolve_left (by omega)
        simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at more
        have side := flag more.1 q
        have go := more.2.resolve_left (by omega)
        exact ih go ⟨i,by rw [read_parent (by omega : x.stride%3=0)];omega,by omega⟩

end CollatzMarks.Side
