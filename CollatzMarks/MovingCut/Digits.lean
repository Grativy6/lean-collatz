import CollatzMarks.MovingCut.Forest

/-! A branch using h incoming odds can still read at most
12−h ternary digits. Consume one digit exactly at a split. -/
namespace CollatzMarks.MovingCut
open Across
variable {h f d s y x z : ℕ}

theorem split {u v r : ℕ} (same : u ≡ v [MOD 3^(r+1)]) :
    u%3=v%3 ∧ u/3 ≡ v/3 [MOD 3^r] := by
  refine ⟨same.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero _)),?_⟩
  rw [pow_succ'] at same
  unfold Nat.ModEq
  rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self v]
  exact congrArg (·/3) (show u%(3*3^r)=v%(3*3^r) from same)

theorem period (price : h+d=12) (same : x ≡ z [MOD 3^d]) (f s y : ℕ) :
    (search f s h y).read x=(search f s h y).read z := by
  induction f generalizing s y h d x z with
  | zero => rfl
  | succ f ih =>
    rw [search]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    next more =>
      dsimp only
      split
      · cases d with
        | zero => omega
        | succ d =>
          obtain ⟨low,high⟩ := MovingCut.split same
          rw [Tree.both,Tree.both,ih price same,Tree.split,Tree.split,low]
          have fee : h+1+d=12 := by omega
          rcases (show z%3=0 ∨ z%3=1 ∨ z%3=2 by omega) with a|a|a
          all_goals
            rw [a]
            exact congrArg (fun b => (search f (s+1) h (2*y)).read z || b)
              (ih fee high _ _)
      exact ih price same _ _

theorem first_period (same : x ≡ z [MOD 3^12]) :
    firstTree.read x=firstTree.read z := by
  simp only [firstTree,root,Tree.both,period (by decide : 0+12=12) same]

theorem both_period (same : x ≡ z [MOD 3^12]) :
    bothTree.read x=bothTree.read z := by
  obtain ⟨low,high⟩ := MovingCut.split (r:=11) same
  rw [bothTree,Tree.both,Tree.both,first_period same,extraTree,
    Tree.both,Tree.both,period (by decide : 0+12=12) same,Tree.split,Tree.split,low]
  unfold Tree.digit
  split_ifs <;> rw [period (by decide : 1+11=12) high]

def readAt (arm : Bool) := if arm then bothTree else firstTree

def signal (arm : Bool) (r u : ℕ) := (readAt arm).read (column r+729*u)

theorem stored (arm : Bool) (q : ℕ) :
    signal arm ((5+12*q)%2187) (q/729%729)=(readAt arm).read q := by
  rw [signal,low_column,←Nat.mod_mul]
  have same : q%(729*729) ≡ q [MOD 3^12] := Nat.mod_mod ..
  cases arm
  · exact first_period same
  exact both_period same

theorem read_one (q : ℕ) :
    signal false ((5+12*q)%2187) (q/729%729)=true ↔ By (5+12*q) 1 := by
  rw [stored]; exact start_iff q

theorem read_three (q : ℕ) :
    signal (decide ((5+12*q)%8=5)) ((5+12*q)%2187) (q/729%729)=true ↔ By (5+12*q) 3 := by
  simp only [stored,readAt,decide_eq_true_eq]
  exact stop_iff q

end CollatzMarks.MovingCut
