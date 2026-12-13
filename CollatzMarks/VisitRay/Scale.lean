import CollatzMarks.VisitRay.Family

/-! Compare the two source strides using ordinary time. The
additive error of a path costs less than one binary block. -/
namespace CollatzMarks.VisitRay
open Reverse
variable {n i p j d : ℕ}

private theorem guard (p j : ℕ) :
    3^oddMoves p j*p ≤ 2^halves p j*((collatzStep^[j]) p) ∧
    2^halves p j*((collatzStep^[j]) p+1) ≤ 3^oddMoves p j*(p+2^halves p j) := by
  induction j with
  | zero => simp [oddMoves,halves]
  | succ j ih =>
    obtain ⟨low,high⟩ := ih
    by_cases even : (collatzStep^[j]) p%2=0
    · obtain ⟨a,b,c⟩ := halve even
      have eq : 2^halves p (j+1)*((collatzStep^[j+1]) p) =
          2^halves p j*((collatzStep^[j]) p) := by
        rw [a,c,pow_succ,Nat.mul_assoc,show 2*((collatzStep^[j]) p/2)=(collatzStep^[j]) p by omega]
      rw [Nat.mul_succ (2^halves p (j+1)),eq,b,c,pow_succ]
      have fee : 2^halves p j ≤ 3^oddMoves p j * 2^halves p j :=
        Nat.le_mul_of_pos_left _ (by positivity)
      rw [show p+2^halves p j*2=p+2^halves p j+2^halves p j by omega,
        Nat.mul_add (3^_)]
      rw [Nat.mul_succ (2^_)] at high
      exact ⟨low,by omega⟩
    obtain ⟨a,b,c⟩ := triple even
    rw [a,b,c,pow_succ']
    constructor
    · rw [Nat.mul_assoc,Nat.mul_succ,Nat.mul_left_comm (2^_)]
      exact (Nat.mul_le_mul_left 3 low).trans (Nat.le_add_right ..)
    rw [Nat.mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left 3 high)
    rw [Nat.mul_left_comm 3]
    exact Nat.mul_le_mul_left _ (by omega)

theorem envelope (p j : ℕ) :
    3^oddMoves p j*p ≤ 2^halves p j*((collatzStep^[j]) p) ∧
    2^halves p j*((collatzStep^[j]) p) < 3^oddMoves p j*(p+2^halves p j) :=
  ⟨(guard p j).1,(Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.two_pow_pos _)).trans_le
    (guard p j).2⟩

theorem slopes (ok : Ready n d i p j) :
    3^oddMoves p j * velocity n d i p j * 2^halves n i =
      3^oddMoves n i * stride n d i * 2^halves p j := by
  unfold velocity stride
  calc
    _ = 3^(oddMoves p j+(oddMoves n i+d-oddMoves p j)) * 2^halves n i * 12 * 2^halves p j := by
        rw [pow_add]; ring
    _ = _ := by rw [Nat.add_sub_of_le ok.2.2,pow_add]; ring

theorem common (ok : Ready n d i p j) :
    stride n d i*p < velocity n d i p j*(n+2^halves n i) ∧
    velocity n d i p j*n < stride n d i*(p+2^halves p j) := by
  have a := envelope n i
  have b := envelope p j
  rw [ok.2.1] at b
  have eq : 3^oddMoves p j * 2^halves n i * velocity n d i p j =
      3^oddMoves n i * 2^halves p j * stride n d i := by
    rw [Nat.mul_right_comm,Nat.mul_right_comm (3^oddMoves n i),slopes ok]
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=3^oddMoves p j * 2^halves n i)
    rw [←Nat.mul_assoc _ (velocity ..),eq]
    calc
      _ = (2^halves n i * stride n d i)*(3^oddMoves p j*p) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ b.1
      _ = (2^halves p j * stride n d i)*(2^halves n i*((collatzStep^[i]) n)) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left a.2 (by unfold stride; positivity)
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_left (a:=3^oddMoves n i * 2^halves p j)
  rw [←Nat.mul_assoc _ (stride ..),←eq]
  calc
    _ = (2^halves p j * velocity n d i p j)*(3^oddMoves n i*n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ a.1
    _ = (2^halves n i * velocity n d i p j)*(2^halves p j*((collatzStep^[i]) n)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left b.2 (by unfold velocity; positivity)
    _ = _ := by ring

end CollatzMarks.VisitRay
