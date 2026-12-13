import CollatzMarks.Fourth.Short
import CollatzMarks.Fourth.Pack

/-! A coarser reader knows n modulo 3^13, the deadline, and that
the straight descent at 77 modulo 96 has already been removed.
Count the readings that start or stop needing the binary distinction. -/
namespace CollatzMarks.Fourth
open MovingCut Across Finset

open private triples from CollatzMarks.Across.Count

private theorem split_count (k : ℕ) (t : Tree) :
    Tree.count (6+k) t =
      ∑ j ∈ range (3^k), Tree.count 6 (Tree.skip k t j) := by
  induction k generalizing t with
  | zero => simp [Tree.skip]
  | succ k ih =>
    rw [pow_succ',triples]
    have one (r : ℕ) (lo : r<3) :
        (∑ i ∈ range (3^k), Tree.count 6 (Tree.skip (k+1) t (r+3*i))) =
          Tree.count (6+k) (t.next r) := by
      rw [ih]
      refine sum_congr rfl ?_
      intro i _
      rw [Tree.skip,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo,
        Nat.add_mul_div_left _ _ (by decide : 0<3),Nat.div_eq_of_lt lo,Nat.zero_add]
    rw [one 0 (by decide),one 1 (by decide),one 2 (by decide)]
    change Tree.count (6+k+1) t = _
    cases t with
    | node a b c => rfl
    | none =>
      rw [Tree.count]
      have h : Tree.count (6+k) .none = 0 := by
        rw [Nat.add_comm 6 k,show k+6=k+5+1 by omega, Tree.count]
      simp [Tree.next,h]
    | all =>
      rw [Tree.count, pow_succ]
      have h : Tree.count (6+k) .all = 3^(6+k) := by
        rw [Nat.add_comm 6 k,show k+6=k+5+1 by omega, Tree.count]
      simp only [Tree.next,h];omega

def totalSlots (z : ℕ) := ((List.range 729).map fun j => Tree.slot z (Tree.index 6 j)).sum

theorem from_pack (t : Tree) (z : ℕ) (ok : Tree.pack 6 t=z) :
    Tree.count 12 t = totalSlots z := by
  rw [split_count 6,totalSlots,←List.sum_toFinset _ List.nodup_range,List.toFinset_range,←ok]
  exact sum_congr rfl (fun j _ => (Tree.extract t 6 j).symm)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem known_totals : totalSlots packedFirst=116986 ∧ totalSlots packedBoth=338135 ∧
    totalSlots packed=137844 := by decide +kernel

def records (t : Tree) := (range (3^12)).filter (fun q => t.read q=true)

theorem count_records (t : Tree) : (records t).card = Tree.count 12 t := by
  rw [records,card_filter,Tree.count_sum]
  exact sum_congr rfl (fun j _ => by simp [Bool.toNat])

set_option maxRecDepth 24576 in
set_option maxHeartbeats 80000000 in
set_option Elab.async false in
theorem populations :
    Tree.count 12 firstTree=116986 ∧ Tree.count 12 bothTree=338135 ∧
    Tree.count 12 unionTree=137844 ∧ Tree.count 12 (unionTree.join bothTree)=342146 := by
  rw [from_pack _ _ checkedFirst,from_pack _ _ checkedBoth,from_pack _ _ checked]
  exact ⟨known_totals.1,known_totals.2.1,known_totals.2.2,by decide +kernel⟩

end CollatzMarks.Fourth
