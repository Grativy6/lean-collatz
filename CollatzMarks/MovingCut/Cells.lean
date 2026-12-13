import CollatzMarks.MovingCut.First
import CollatzMarks.MovingCut.Both
import CollatzMarks.MovingCut.Digits

/-! The old cell label retains the new information too.
The third-step test uses the binary row modulo eight. -/
namespace CollatzMarks.MovingCut
open Finset Across LocalFloor
variable {n : ℕ}

def high (arm : Bool) (r : ℕ) :=
  Tree.slot (if arm then packedBoth else packedFirst) (Tree.index 6 (column r))

theorem total (arm : Bool) (r : ℕ) :
    high arm r = ∑ u ∈ range 729, (signal arm r u).toNat := by
  have pack : (if arm then packedBoth else packedFirst)=Tree.pack 6 (readAt arm) := by
    cases arm
    · exact checkedFirst.symm
    exact checkedBoth.symm
  rw [high,pack,Tree.extract,Tree.count_sum]
  exact sum_congr rfl fun i _ => congrArg Bool.toNat
    (Tree.decoded (readAt arm) (show column r < 3^6 from Nat.mod_lt _ (by decide : 0 < 729)) i)

def useBoth (row : ℕ) := decide (row%8=5)
def cell (later : Bool) (x : Label × ℕ) :=
  signal (later && useBoth x.1.1) x.1.2 x.2

theorem first_cell (mark : n%12=5) : cell false (label n)=true ↔ By n 1 := by
  have rep : n=5+12*(n/12) := by omega
  have eq := read_one (n/12)
  rw [←rep] at eq
  exact eq

theorem third_cell (mark : n%12=5) : cell true (label n)=true ↔ By n 3 := by
  have rep : n=5+12*(n/12) := by omega
  have eq := read_three (n/12)
  rw [←rep] at eq
  unfold cell label key useBoth
  simp only [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2048),Bool.true_and]
  exact eq

noncomputable def hits (later : Bool) :=
  Across.grid.filter fun x => cell later x=true
noncomputable def left := Across.grid \ hits true

theorem hit_one (n : ℕ) : label n ∈ hits false ↔ key n ∈ live ∧ By n 1 := by
  rw [hits,mem_filter,grid_iff]
  exact and_congr_right fun h => first_cell (marked h)

theorem hit_three (n : ℕ) : label n ∈ hits true ↔ key n ∈ live ∧ By n 3 := by
  rw [hits,mem_filter,grid_iff]
  exact and_congr_right fun h => third_cell (marked h)

theorem survives (n : ℕ) : label n ∈ left ↔ key n ∈ live ∧ ¬By n 3 := by
  rw [left,mem_sdiff,grid_iff,hit_three]; tauto

theorem monotone {h k : ℕ} (le : h ≤ k) (yes : By n h) : By n k := by
  obtain ⟨p,small,mark,hit⟩ := yes
  exact ⟨p,small,mark,hit.extend le⟩

theorem ordered : Across.removed ⊆ hits false ∧ hits false ⊆ hits true := by
  constructor
  · intro x h
    obtain ⟨n,⟨_,eq⟩,_⟩ := realised (mem_filter.mp h).1
    rw [←(show label n=x from eq)] at h ⊢
    obtain ⟨ok,vis⟩ := (Across.direct _).mp h
    exact (hit_one _).mpr ⟨ok,monotone (by decide : 0 ≤ 1) ((zero _).mpr vis)⟩
  intro x h
  obtain ⟨n,⟨_,eq⟩,_⟩ := realised (mem_filter.mp h).1
  rw [←(show label n=x from eq)] at h ⊢
  obtain ⟨ok,vis⟩ := (hit_one _).mp h
  exact (hit_three _).mpr ⟨ok,monotone (by decide) vis⟩

end CollatzMarks.MovingCut
