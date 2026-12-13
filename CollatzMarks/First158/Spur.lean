import CollatzMarks.First158.Route

/-! A finite tree may keep one designated affine source. Prune
other branches using the existing allowance checker. At the
designated source the budget must be exhausted, so even an
arbitrarily late visit cannot hide another starting checkpoint. -/
namespace CollatzMarks.First158
open FirstCheckpoint Entrance Route Reverse
variable {n l x : Line} {q d f j p : ℕ}

def sole (n l : Line) : ℕ → ℕ → Line → Bool
  | 0,d,x => Side.priceTree n 48 d x ||
      (d==0 && x.stride==l.stride && x.start==l.start)
  | f+1,d,x => Side.priceTree n 48 d x ||
      (Side.guard n x && sole n l f d (twice x) &&
       (d==0 || (x.stride%6==0 && (x.start%6!=4 || sole n l f (d-1) (parent x)))))

private theorem no_zero (rem : p%12=5) (free : oddMoves p j≤0) : j=0 := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [show j+1=1+j by omega,oddMoves_add] at free
    have fee : oddMoves p 1=1 := by simp [oddMoves,oddUpdate,show p%2≠0 by omega]
    omega

theorem sole_ok (yes : sole n l f d x=true) (small : p<n.value q) (mark : p%12=5)
    (hit : (collatzStep^[j]) p=x.value q) (cap : oddMoves p j≤d) :
    p=l.value q ∧ j=f ∧ oddMoves p j=d := by
  by_cases empty : Side.priceTree n 48 d x=true
  · exact False.elim (Side.priceTree_ok empty small mark ⟨j,hit,cap⟩)
  induction f generalizing d x j with
  | zero =>
    rw [sole,Bool.or_eq_true] at yes
    have rest := yes.resolve_left empty
    simp only [Bool.and_eq_true,beq_iff_eq] at rest
    obtain ⟨⟨a,b⟩,c⟩ := rest
    subst d
    have z := no_zero mark cap
    rw [z,Function.iterate_zero_apply,Line.value,b,c] at hit
    exact ⟨hit,z,Nat.eq_zero_of_le_zero cap⟩
  | succ f ih =>
    rw [sole,Bool.or_eq_true] at yes
    have next := yes.resolve_left empty
    rw [Bool.and_eq_true,Bool.and_eq_true] at next
    have ne : p≠x.value q := by
      have gate := next.1.1
      simp only [Side.guard,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at gate
      rcases gate with h|⟨cycle,wrong⟩
      · exact (small.trans_le (read_le h q)).ne
      rintro rfl
      exact wrong ((flag cycle q).symm.trans mark)
    cases j with
    | zero => exact (ne hit).elim
    | succ j =>
      rw [Function.iterate_succ_apply',collatzStep] at hit
      rw [oddMoves,oddUpdate] at cap ⊢
      split at hit
      · next parity =>
        rw [Nat.even_iff] at parity
        have go : (collatzStep^[j]) p=(twice x).value q := by rw [read_twice];omega
        have pay : oddMoves p j≤d := by omega
        have openLine : ¬Side.priceTree n 48 d (twice x)=true :=
          fun h => Side.priceTree_ok h small mark ⟨j,go,pay⟩
        obtain ⟨a,b,c⟩ := ih next.1.2 go pay openLine
        exact ⟨a,by omega,by rw [if_pos parity];omega⟩
      next parity =>
        rw [Nat.even_iff] at parity
        rw [if_neg parity] at cap ⊢
        have alt := next.2
        simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at alt
        obtain ⟨mod6,other⟩ := alt.resolve_left (by omega)
        have side := flag mod6 q
        have ok := other.resolve_left (by omega)
        have go : (collatzStep^[j]) p=(parent x).value q := by
          rw [read_parent (by omega : x.stride%3=0)];omega
        have pay : oddMoves p j≤d-1 := by omega
        have openLine : ¬Side.priceTree n 48 (d-1) (parent x)=true :=
          fun h => Side.priceTree_ok h small mark ⟨j,go,pay⟩
        obtain ⟨a,b,c⟩ := ih ok go pay openLine
        exact ⟨a,by omega,by omega⟩

end CollatzMarks.First158
