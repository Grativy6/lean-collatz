import CollatzMarks.Allowance.Precision

/-! With one more odd update a smaller checkpoint can reach
the start itself. This is the complete direct list at cost twelve
on the entire even half of 852989. -/
namespace CollatzMarks.Full158
open Allowance Route Reverse Entrance
variable {t p j d : ℕ}

def directLine : Line := ⟨6442450944,6240032681⟩

def directLeaf (a x : Line) (j : ℕ) :=
  decide (j=31 ∧ a=⟨729,706⟩ ∧ x=directLine)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem direct_test : Allowance.tree directLeaf 40 ⟨1,0⟩ source source 12 0 = true :=
  by decide +kernel

theorem forward (q : ℕ) :
    let t := 729*q+706
    let p := directLine.value q
    p < Side.home t ∧ p%12=5 ∧
    (collatzStep^[31]) p = Side.home t ∧ oddMoves p 31=12 := by
  have h := path (s:=19) (x:=6240032681) (a:=12) (y:=6325167101)
    (by decide +kernel) (12288*q)
  rw [show 2^19*(12288*q)+6240032681=directLine.value q by
      unfold directLine Line.value; dsimp; ring,
    show 3^12*(12288*q)+6325167101=Side.home (729*q+706) by unfold Side.home; ring] at h
  exact ⟨by unfold Side.home directLine Line.value; dsimp; omega,
    by unfold directLine Line.value; dsimp; omega,h⟩

theorem direct_only (lt : p < Side.home t) (mark : p%12=5)
    (hit : (collatzStep^[j]) p=Side.home t) (cap : oddMoves p j ≤ 12) :
    j=31 ∧ oddMoves p j=12 ∧ ∃ q, t=729*q+706 ∧ p=directLine.value q := by
  have eq : Side.home t = source.value t := by unfold Side.home source Line.value; dsimp; omega
  rw [eq] at lt hit
  obtain ⟨⟨a,b,q,choice,index,visitor⟩,fee⟩ := tree_ok direct_test lt mark hit cap
  rw [Nat.zero_add,directLeaf,decide_eq_true_eq] at choice
  obtain ⟨clock,rfl,rfl⟩ := choice
  simp only [Line.value,one_mul,Nat.add_zero] at index
  exact ⟨clock,fee,q,index.symm,visitor.symm⟩

theorem direct_iff (dl : d ≤ 12) :
    Side.By t d 0 ↔ d=12 ∧ t%729=706 := by
  constructor
  · rintro ⟨p,lt,mark,hit⟩
    rw [at_last,Function.iterate_zero_apply,oddMoves,Nat.zero_add] at hit
    obtain ⟨j,go,cost⟩ := hit
    obtain ⟨_,paid,q,row,_⟩ := direct_only lt mark go (cost.trans dl)
    omega
  rintro ⟨rfl,tag⟩
  have eq : t=729*(t/729)+706 := by rw [←tag,Nat.div_add_mod]
  obtain ⟨lt,mark,go,fee⟩ := forward (t/729)
  rw [eq]
  exact ⟨_,lt,mark,0,le_rfl,31,go,fee.le⟩

theorem excludes_706 (tag : t%729=706) : ¬LeastFailingReturn (Side.home t) := by
  obtain ⟨p,lt,mark,i,_,j,go,_⟩ := (direct_iff le_rfl).mpr ⟨rfl,tag⟩
  exact fun bad => bad.no_smaller_meeting lt mark ⟨i,j,go.symm⟩

end CollatzMarks.Full158
