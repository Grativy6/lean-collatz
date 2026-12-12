import CollatzMarks.Guards.GuardGate
import CollatzMarks.Roll.PairBridge

/-! Count only B's witnesses that survive A's additional binary guard.
All lower bounds are witnessed inside the intersection itself. -/
namespace CollatzMarks.JointCut
open Finset Thin Guards Guards.Mode
open PrefixCut
open private pair lookup_pull from CollatzMarks.Guards.GuardCount
open private odds_next from CollatzMarks.Thin
open private residue_odds from CollatzMarks.GateCount
open private count_le from CollatzMarks.Window
open private location admitted two_columns removed_in subtract from CollatzMarks.Roll.PrefixCut

/-- Restrict the last row to free states with at least 43 odd moves.
These can be extended by either of the last two bits in either order. -/
private def finish (k : ℕ) : Row := ⟨if 43≤k then 1 else 0,0,0,0⟩

private def totalFrom : ℕ → List Row → ℕ
  | 0,w => (lookup w 12).holding
  | t+1,w => totalFrom t (pull 9 (18+t) (18+t+1) 0 w)

private theorem initial {r : ℕ} (hr : PrefixCut.seed r) :
    read 9 r 18 = carry ∧ odds 18 r=12 := by
  rcases hr with rfl|rfl <;> decide +kernel

private theorem from_prefix {r : ℕ} (hr : PrefixCut.seed r) (t : ℕ) (w : List Row) :
    totalFrom t w = ∑ i ∈ range (2^t), evaluate 9 (18+t) (child r i) w := by
  induction t generalizing w with
  | zero =>
    obtain ⟨beginning,cost⟩ := initial hr
    rw [totalFrom,pow_zero,sum_range_one,evaluate,show child r 0=r by simp [child],
      Nat.add_zero,beginning,cost]
    rfl
  | succ t ih =>
    rw [totalFrom,ih,pow_succ 2 t,Nat.mul_two,sum_range_add,←sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    have small : odds (18+t) (child r i) < 18+t+1 := Nat.lt_succ_of_le (count_le _ _)
    rw [show child r (2^t+i)=2^(18+t)+child r i by unfold child;rw [pow_add];ring,
      ←Nat.add_assoc 18 t 1,pair,evaluate,lookup_pull _ _ _ _ _ small,Nat.zero_add]

def liveRows (r : ℕ) := (range (2^48)).filter fun i =>
  read 9 (child r i) 66=free ∧ 43≤odds 66 (child r i)

private theorem count_rows {r : ℕ} (hr : PrefixCut.seed r) :
    (liveRows r).card=totalFrom 48 ((List.range 67).map finish) := by
  rw [liveRows,card_filter,from_prefix hr]
  apply sum_congr rfl
  intro i _
  have small : odds 66 (child r i) < 67 := Nat.lt_succ_of_le (count_le _ _)
  change (if read 9 (child r i) 66=free ∧ 43≤odds 66 (child r i) then 1 else 0) =
    evaluate 9 66 (child r i) _
  rw [evaluate,lookup,List.getElem?_map,List.getElem?_range small]
  cases read 9 (child r i) 66 <;> simp [Row.get,finish]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem live_size {r : ℕ} (hr : PrefixCut.seed r) : (liveRows r).card=1615796242059 := by
  rw [count_rows hr]
  decide +kernel


private theorem pass_of_live {x t : ℕ} (limit : t≤68) (ok : read 9 x t ≠ out) :
    CollatzMarks.Cycle.passes t x=true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Guards.read,Guards.step.eq_def] at ok
    split at ok
    · contradiction
    next h =>
      push Not at h
      have line := (same_line (by omega : 0<t+1) (by omega)).mp h.2
      rw [CollatzMarks.Cycle.passes,ih (by omega) h.1,odds_next,decide_eq_true line]
      rfl

private theorem free_step {t k b : ℕ} (high : enough (t+1) (k+b)) :
    step 9 t k b free ≠ out ∧ step 9 t k b free ≠ odd := by
  simp [step,high,onOdd]
  split_ifs <;> decide

private theorem live_step {m : Mode} (ok : m≠out) (normal : m≠odd) {t k b : ℕ}
    (high : enough (t+1) (k+b)) : step 9 t k b m ≠ out := by
  rw [Guards.step.eq_def,if_neg (not_or_intro ok (not_not.mpr high))]
  cases m <;> simp_all [onOdd] <;> split_ifs <;> decide

private theorem two_more {x n : ℕ} (low : n%2^66=x) (ok : read 9 x 66=free)
    (big : 43 ≤ odds 66 x) : read 9 n 68≠out := by
  subst x
  have initial : read 9 n 66=free := (read_equal 9 (Nat.mod_modEq n (2^66))).symm.trans ok
  rw [residue_odds] at big
  have both : read 9 n 67≠out ∧ read 9 n 67≠odd := by
    rw [Guards.read,initial]
    apply free_step
    unfold enough
    omega
  rw [Guards.read]
  apply live_step both.1 both.2
  have next : 43≤odds 67 n := by rw [odds_next];omega
  unfold enough
  omega

private theorem joint_column {r : ℕ} (hr : PrefixCut.seed r) :
    (pending.filter (fun x => x%2^18=r)).card ≥ 3231592484118 := by
  have h : (liveRows r).card * 2 ≤ (pending.filter (fun x => x%2^18=r)).card := by
    apply two_columns (r:=r) (f:=fun i z => place (child r i) z)
    intro i hi z hz
    obtain ⟨mem,mode,score⟩ := mem_filter.mp hi
    have small : i ∈ source r := mem_filter.mpr
      ⟨mem,pass_of_live (by decide : 66≤68) (by rw [mode];decide : read 9 (child r i) 66 ≠ out),score⟩
    obtain ⟨_,_,col,low,_⟩ := location hr small hz
    obtain ⟨old,rem⟩ := admitted hr small hz
    have live := two_more low mode score
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨old,live⟩,rem⟩,col,low⟩
  rwa [live_size hr] at h

/-- Only subtract AFTER testing admission to the filtered set. -/
theorem net_removed : 6463184968236 ≤ (pending.filter paired).card :=
  removed_in pending (k:=3231592484118) (joint_column (r:=183295) (Or.inl rfl))
    (joint_column (r:=236031) (Or.inr rfl))

theorem saved :
    (pending.filter (fun n => ¬paired n)).card + 6463184968236 ≤ pending.card :=
  subtract pending net_removed

private theorem reduce_size (x n : ℕ) (h : x + 6463184968236 ≤ n)
    (cap : n ≤ 184310453466398923) : x ≤ 184303990281430687 := by omega

theorem ceiling :
    (pending.filter (fun n => ¬paired n)).card ≤ 184303990281430687 :=
  reduce_size (pending.filter (fun n => ¬paired n)).card pending.card saved pending_size

theorem joint_period (floor : CollatzMarks.Cycle.Floor (2^71))
    (tests : ∀ n ∈ pending.filter (fun x => ¬paired x), RunPair.Settled n) {n p : ℕ}
    (hn : 2<n) (hp : 0<p) (ret : (shortcut^[p]) n=n) : 217976794617 ≤ p := by
  refine Guards.from_tests floor ?_ hn hp ret
  intro x hx
  by_cases yes : paired x
  · exact settled yes
  · exact tests _ (mem_filter.mpr ⟨hx,yes⟩)

set_option maxRecDepth 4096 in
theorem sample_remains : Roll.sample ∈ pending ∧ paired Roll.sample ∧ RunPair.Settled Roll.sample := by
  obtain ⟨ok,hit,_⟩ := Roll.sample_verified
  exact ⟨pending_iff.mpr ⟨ok,by decide +kernel⟩,hit,settled hit⟩

end CollatzMarks.JointCut
