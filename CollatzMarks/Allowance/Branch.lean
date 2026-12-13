import CollatzMarks.First158.Spur

/-! Share inverse paths until a further ternary digit is actually
needed. A split changes the parameter, never either clock. The
accepted leaves describe the source index as well as the visitor. -/
namespace CollatzMarks.Allowance
open Route FirstCheckpoint Reverse
open private no_zero from CollatzMarks.First158.Spur
variable {n x t : Line} {q j d p f spent : ℕ}

def part (l : Line) (i : ℕ) : Line := ⟨l.stride*3, l.value i⟩

theorem read_part (l : Line) (i q : ℕ) :
    (part l i).value q = l.value (3*q+i) := by
  unfold Line.value part; dsimp; unfold Line.value; ring

abbrev Accept := Line → Line → ℕ → Bool

def tree (keep : Accept) : ℕ → Line → Line → Line → ℕ → ℕ → Bool
  | 0,_,_,_,_,_ => false
  | f+1,t,n,x,d,r =>
    if Side.priceTree n 1 d x then true
    else if x.stride%3 ≠ 0 then
      [0,1,2].all fun a => tree keep f (part t a) (part n a) (part x a) d r
    else if d=0 then Side.guard n x || keep t x r
    else Side.guard n x && tree keep f t n (twice x) d (r+1) &&
      (x.stride%6==0 && (x.start%6!=4 || tree keep f t n (parent x) (d-1) (r+1)))

private theorem neither (small : p < n.value q) (mark : p%12 = 5)
    (ok : Side.guard n x = true) : p ≠ x.value q := by
  simp only [Side.guard,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
  rcases ok with h|⟨cycle,wrong⟩
  · exact (small.trans_le (read_le h q)).ne
  rintro rfl
  exact wrong ((flag cycle q).symm.trans mark)

def Kept (keep : Accept) (i p j : ℕ) :=
  ∃ a b : Line, ∃ u, keep a b j = true ∧ a.value u = i ∧ b.value u = p

theorem tree_ok {keep : Accept} (cert : tree keep f t n x d spent = true)
    (small : p < n.value q) (mark : p%12 = 5)
    (hit : (collatzStep^[j]) p = x.value q) (cap : oddMoves p j ≤ d) :
    Kept keep (t.value q) p (spent+j) ∧ oddMoves p j = d := by
  induction f generalizing n x t q d spent j with
  | zero => simp [tree] at cert
  | succ f ih =>
    rw [tree] at cert
    split at cert
    · next stop => exact False.elim (Side.priceTree_ok stop small mark ⟨j,hit,cap⟩)
    split at cert
    · have sub := List.all_eq_true.mp cert (q%3) (by simp; omega)
      have val (l : Line) : (part l (q%3)).value (q/3)=l.value q := by
        rw [read_part,Nat.div_add_mod]
      rw [←val n] at small
      rw [←val x] at hit
      rw [←val t]
      exact ih sub small hit cap
    split at cert
    · next free =>
      subst d
      have zero := no_zero mark cap
      rw [zero,Function.iterate_zero_apply] at hit
      rw [Bool.or_eq_true] at cert
      have kept := cert.resolve_left (fun guard => neither small mark guard hit)
      rw [zero,Nat.add_zero]
      exact ⟨⟨t,x,q,kept,rfl,hit.symm⟩,rfl⟩
    rw [Bool.and_eq_true,Bool.and_eq_true] at cert
    cases j with
    | zero => exact (neither small mark cert.1.1 hit).elim
    | succ j =>
      rw [Function.iterate_succ_apply',collatzStep] at hit
      rw [oddMoves,oddUpdate] at cap ⊢
      rw [show spent+(j+1)=spent+1+j by omega]
      split at hit
      · next even =>
        rw [Nat.even_iff] at even
        rw [if_pos even,Nat.add_zero]
        exact ih cert.1.2 small (by rw [read_twice]; omega) (by omega)
      next odd =>
        rw [Nat.even_iff] at odd
        rw [if_neg odd] at cap ⊢
        have alt := cert.2
        simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at alt
        have residue := flag alt.1 q
        have sub := alt.2.resolve_left (by omega)
        have go : (collatzStep^[j]) p=(parent x).value q := by
          rw [read_parent (by omega : x.stride%3=0)]; omega
        have result := ih sub small go (by omega)
        exact ⟨result.1,by omega⟩

end CollatzMarks.Allowance
