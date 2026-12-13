import CollatzMarks.Seventh.Pack

/-! Counts for one parent. The certificate for the first four
ticks remains the source of each previously recorded hit. -/
namespace CollatzMarks.Seventh
open Finset Across LocalFloor MovingCut

def before : Arm → ℕ → ℕ
  | .b | .c => high true
  | _ => Fourth.height4

def added (k : Arm) (x : ℕ) := Tree.slot (bits k) (Tree.index 6 (column x))
def height (k : Arm) (x : ℕ) := before k x + added k x

private theorem old_size (k : Arm) (x : ℕ) :
    before k x = ∑ u ∈ range 729, ((earlier k).read (column x+729*u)).toNat := by
  cases k
  · exact Fourth.total4 x
  · exact total true x
  · exact total true x
  · exact Fourth.total4 x
  exact Fourth.total4 x

theorem size (x : Label) :
    height (arm x.1) x.2 = ∑ u ∈ range 729, (cell (x,u)).toNat := by
  let k := arm x.1
  have gain : added k x.2=∑ u ∈ range 729, ((delta k).read (column x.2+729*u)).toNat := by
    rw [added,←checked,Tree.extract,Tree.count_sum]
    exact sum_congr rfl fun j _ => congrArg Bool.toNat
      (Tree.decoded (delta k) (show column x.2 < 3^6 from Nat.mod_lt _ (by decide : 0<729)) j)
  rw [height,old_size,gain,←sum_add_distrib]
  exact sum_congr rfl (fun i _ => (plus k (column x.2+729*i)).symm)

theorem old_height {x : Label} (ok : x ∈ live) :
    before (arm x.1) x.2=Fourth.height (useBoth x.1) x.2 := by
  have dy := of_decide_eq_true (List.mem_filter.mp (LocalFloor.member _ |>.mp
    (mem_sdiff.mp ok).1).1.1).2
  have small := List.mem_range.mp (List.mem_filter.mp (LocalFloor.member _ |>.mp
    (mem_sdiff.mp ok).1).1.1).1
  rcases dy.2 with h|h|h
  · rw [show useBoth x.1=false by unfold useBoth;exact decide_eq_false (by omega)]
    rcases arm_first h with e|e|e <;> rw [e] <;> rfl
  · rw [arm_other h,show useBoth x.1=true by unfold useBoth;exact decide_eq_true (by omega)];rfl
  rw [arm_narrow h,show useBoth x.1=true by unfold useBoth;exact decide_eq_true (by omega)];rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem little : ∀ j ∈ List.range 729,
    Tree.slot (bits .a) j ≤ 69 ∧ Tree.slot (bits .b) j ≤ 10 ∧ Tree.slot (bits .d) j ≤ 1 :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
private theorem narrow_max : ∀ j ∈ List.range 2187,
    Route.survivingColumn (Refined.row 2037) j=true → height .c j ≤ 715 :=
  by decide +kernel

theorem maximum {x : Label} (ok : x ∈ live) : height (arm x.1) x.2 ≤ 715 := by
  obtain ⟨⟨row,lt⟩,pass⟩ := (LocalFloor.member _).mp (mem_sdiff.mp ok).1
  have prev := Fourth.maximum ok
  rw [←old_height ok] at prev
  have lim := little _ (List.mem_range.mpr (Tree.idx (k:=6) (column x.2)))
  have small := List.mem_range.mp (List.mem_filter.mp row).1
  cases h : arm x.1 with
  | c =>
    have eq : x.1=2037 := by
      clear * - h small
      unfold arm at h
      split_ifs at h
      all_goals first | contradiction | omega
    rw [eq] at pass
    exact narrow_max _ (List.mem_range.mpr lt) pass
  | a => rw [h] at prev; exact (Nat.add_le_add prev lim.1).trans (by decide)
  | b => rw [h] at prev; exact (Nat.add_le_add prev lim.2.1).trans (by decide)
  | d => rw [h] at prev; exact (Nat.add_le_add prev lim.2.2).trans (by decide)
  | quiet =>
    rw [h] at prev
    simpa [height,added,Tree.slot,bits] using (prev.trans (by decide : 607 ≤ 715))

end CollatzMarks.Seventh
