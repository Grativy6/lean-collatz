import CollatzMarks.MovingCut.Three

/-! The two extra inverses at tick three consume different
numbers of trits. Only the second one splits before the search. -/
namespace CollatzMarks.MovingCut
open Across

def firstTree : Tree :=
  root.join ((search 16 4 0 85).join (search 14 6 0 341))

def extraTree : Tree :=
  (search 20 0 0 4).join
    (.node (search 20 0 1 1) (search 20 0 1 5) (search 20 0 1 9))

def bothTree := firstTree.join extraTree

theorem start_iff (q : ℕ) : firstTree.read q = true ↔ By (5+12*q) 1 := by
  rw [firstTree,Tree.both,Tree.both,Bool.or_eq_true,Bool.or_eq_true,
    root,sound (by decide : 0+20=20) (by decide : 0≤12),
    sound (by decide : 4+16=20) (by decide : 0≤12),
    sound (by decide : 6+14=20) (by decide : 0≤12),
    one (by omega),One]
  rw [show value 4 85 q=16*(5+12*q)+5 by unfold value; ring,
      show value 6 341 q=64*(5+12*q)+21 by unfold value; ring]
  rfl

theorem extra_iff (q : ℕ) : extraTree.read q = true ↔ Extra q := by
  rw [extraTree,Tree.both,Bool.or_eq_true,Tree.split,Extra,
    sound (by decide : 0+20=20) (by decide : 0 ≤ 12)]
  refine or_congr Iff.rfl ?_
  rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with a|a|a
  all_goals
    rw [a]
    simp only [Tree.digit, ↓reduceIte, Nat.one_ne_zero,
      show (2:ℕ)≠0 by decide, show (2:ℕ)≠1 by decide]
    rw [sound (by decide : 0+20=20) (by decide : 1 ≤ 12)]
    apply iff_of_eq
    congr 1
    unfold value
    omega

theorem stop_iff (q : ℕ) :
    (if (5+12*q)%8=5 then bothTree else firstTree).read q=true ↔ By (5+12*q) 3 := by
  rw [three]
  by_cases e : (5+12*q)%8=5
  · rw [if_pos e,bothTree,Tree.both,Bool.or_eq_true,start_iff,one (by omega),extra_iff,
      and_iff_right (by omega : q%2=0)]
  rw [if_neg e,start_iff,one (by omega)]
  simp [show q%2≠0 by omega]

end CollatzMarks.MovingCut
