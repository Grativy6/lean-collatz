import CollatzMarks.SievePath.Count

/-! Count actual binary children over the 44,074 old
checkpoint addresses. At a fixed binary row the ternary
columns have equal counts, even when the children differ. -/
namespace CollatzMarks.SievePath
open Thin
open private profile_shift count_le from CollatzMarks.Window
open private widths widths_correct from CollatzMarks.SplitCover
variable {a d : ℕ}

theorem initial (a : ℕ) : odds 11 a=odds 11 (a%2048) := by
  have eq : a=2^11*(a/2048)+a%2048 := by omega
  unfold odds
  conv_lhs => rw [eq,profile_shift]

theorem row_size (a d : ℕ) : (survivors a d).card=(survivors (a%2048) d).card := by
  rw [←width_eq,←width_eq,initial a]

def rows := (List.range 2048).filter (fun i => decide (DyadicCandidate i))
def cells (d : ℕ) :=
  (rows.map fun i => Route.columnCount (Refined.row i) * (survivors i d).card).sum

def weight (a : ℕ) := Route.cachedWidth Refined.row widths (Refined.row a)

theorem lookup (a : ℕ) : weight a = Route.columnCount (Refined.row a) := by
  unfold weight Route.cachedWidth
  split
  · next e he =>
    have hr : Refined.row e.1 = Refined.row a := eq_of_beq (List.find?_some
      (p := fun f : ℕ × ℕ => Refined.row f.1 == Refined.row a) he)
    rw [←hr]
    exact (widths_correct e (List.mem_of_find?_eq_some he)).symm
  · rfl

theorem fast (d : ℕ) : cells d =
    (rows.map fun i => weight i*width d (odds 11 i)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [lookup,width_eq]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gates : ∀ i∈rows, weight i=0 ∨ 5≤odds 11 i := by decide +kernel

theorem score0 (cand : Refined.Candidate a) : 5≤odds 11 a := by
  have inside : a%2048∈rows :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),decide_eq_true cand.1⟩
  rw [initial]
  rcases gates _ inside with none|yes
  · rw [lookup,Route.columnCount,List.countP_eq_zero] at none
    have h := none (a%2187) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have keep := cand.2
    simp [keep] at h
  exact yes

theorem survives_rise {k : ℕ} (cand : Refined.Candidate a)
    (full : score a d k=odds 11 a+d) : alive a d k := by
  intro j small
  have upper (i : ℕ) : score a (i+1) k≤score a i k+1 := by
    rcases Thin.split a i k with ⟨h,_⟩|⟨h,_⟩ <;> omega
  have high : score a d k≤score a j k+(d-j) := by
    clear * - small upper
    induction d,small using Nat.le_induction with
    | base => omega
    | succ d _ ih => have := upper d;omega
  unfold bar
  have := score0 cand
  omega

theorem every_parent (cand : Refined.Candidate a) (d : ℕ) :
    (survivors a d).Nonempty := by
  obtain ⟨k,le,full⟩ := rising_child a d
  exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr le,survives_rise cand full⟩⟩

theorem subset (a r : ℕ) : survivors a (8*r) ⊆ remaining a r := by
  intro k keep
  obtain ⟨lt,yes⟩ := Finset.mem_filter.mp keep
  have old := retained yes
  rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp lt)] at old

theorem earlier_bound (r : ℕ) : cells (8*r) ≤ children r := by
  unfold cells rows children
  apply List.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Finset.card_le_card (subset i r))

end CollatzMarks.SievePath
