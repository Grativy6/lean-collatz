import CollatzMarks.Allowance.Branch

/-! All visitors at step 19 on the entire even line. The
53 and 150 families exhaust the accepted leaves at price 19. -/
namespace CollatzMarks.Allowance
open Route Reverse Thin Entrance
variable {t p j : ℕ}

def source : Line := ⟨8957952,852989⟩
def cut19 : Line := ⟨28697814,2732656⟩
def fast : Line := ⟨1610612736,351917033⟩
def late : Line := ⟨1610612736,994836521⟩
def list19 (a x : Line) (j : ℕ) : Bool :=
  decide (j=47 ∧ ((a=⟨243,53⟩ ∧ x=fast) ∨ (a=⟨243,150⟩ ∧ x=late)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem branch_check : tree list19 53 ⟨1,0⟩ source cut19 19 0 = true := by decide +kernel

theorem nineteen (t : ℕ) :
    (collatzStep^[19]) (Side.home t) = cut19.value t ∧ oddMoves (Side.home t) 19=8 := by
  have h := path (s:=11) (x:=852989) (a:=8) (y:=2732656) (by decide +kernel) (4374*t)
  rw [show 2^11*(4374*t)+852989=Side.home t by unfold Side.home; ring,
      show 3^8*(4374*t)+2732656=cut19.value t by unfold cut19 Line.value; dsimp; ring] at h
  exact h

theorem visitors (small : p < Side.home t) (mark : p%12=5)
    (hit : (collatzStep^[j]) p = (collatzStep^[19]) (Side.home t))
    (cap : oddMoves p j ≤ 19) :
    j=47 ∧ oddMoves p j=19 ∧
      ∃ q, (t=243*q+53 ∧ p=fast.value q) ∨ (t=243*q+150 ∧ p=late.value q) := by
  rw [(nineteen t).1] at hit
  rw [show Side.home t=source.value t by unfold Side.home source Line.value; dsimp; omega] at small
  obtain ⟨⟨a,b,q,kept,i,v⟩,fee⟩ := tree_ok branch_check small mark hit cap
  rw [Nat.zero_add,list19,decide_eq_true_eq] at kept
  simp only [Line.value,one_mul,Nat.add_zero] at i
  refine ⟨kept.1,fee,q,?_⟩
  rcases kept.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨i.symm,v.symm⟩
  exact .inr ⟨i.symm,v.symm⟩

end CollatzMarks.Allowance
