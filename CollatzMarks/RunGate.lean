import CollatzMarks.RunPair
import CollatzMarks.Carry

/-! Count the surviving binary prefixes after the first odd run.
Each level of length at least six deletes one new prefix, 1^(d-1)00.
Its continuations would have many different scores. Charge the whole
family once at its root. -/

namespace CollatzMarks.RunPair
open Thin CollatzMarks.Cycle Finset
open private odds_next from CollatzMarks.Thin
open private count_le from CollatzMarks.Window
open private residue_odds passes_equal next_counts entry initial pair from CollatzMarks.GateCount
open private odd_end from CollatzMarks.RunPair

private def tip (d : ℕ) := 2^(d-1)-1

private theorem tip_lt (d : ℕ) : tip d < 2^d := by
  have := Nat.two_pow_pos (d-1)
  have := Nat.pow_le_pow_right (by decide : 0<2) (show d-1 ≤ d by omega)
  unfold tip
  omega

private theorem tip_run (d : ℕ) :
    Rising (tip d) (d-1) ∧ (shortcut^[d-1]) (tip d)%2=0 := by
  apply odd_end (u:=1) (by decide)
  unfold tip
  have := Nat.two_pow_pos (d-1)
  omega

private theorem score_rise {r x : ℕ} (h : Rising x r) : odds r x=r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have first : Rising x r := fun j hj => h j (by omega)
    rw [odds_next,ih first]
    simp [oddUpdate,h r (by omega)]

private theorem same_odds {d x y : ℕ} (eq : x ≡ y [MOD 2^d]) : odds d x=odds d y := by
  rw [←residue_odds d x,←residue_odds d y]
  exact congrArg (odds d) eq

/-- The last test inspects the previous d parities and the new score.
For d below five the ordinary ratio test already rules out two evens
following a run of d-1 odds. -/
def single : ℕ → ℕ → Bool
  | 0, _ => true
  | d+1,x => single d x && !decide (5≤d ∧ x%2^d=tip d ∧ odds (d+1) x=d-1)

theorem single_equal {d x y : ℕ} (eq : x ≡ y [MOD 2^d]) : single d x=single d y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have old := eq.of_dvd (pow_dvd_pow (2:ℕ) (by omega : d≤d+1))
    rw [single,single,ih old,same_odds eq,show x%2^d=y%2^d from old]

theorem survives {n : ℕ} (fail : LeastUnitFailure n) (d : ℕ) : single d n=true := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [single,ih,Bool.true_and,Bool.not_eq_true',decide_eq_false_iff_not]
    rintro ⟨lo,code,last⟩
    have eq : n ≡ tip d [MOD 2^d] := code.trans (Nat.mod_eq_of_lt (tip_lt d)).symm
    have same := (Carry.same_iff _ _ _).mpr eq
    obtain ⟨up,e⟩ := tip_run d
    have rise : Rising n (d-1) := fun j hj => (same j (by omega)).trans (up j hj)
    have even := (same (d-1) (by omega)).trans e
    have step := odds_next (d-1) n
    rw [Nat.sub_add_cancel (by omega : 1≤d),score_rise rise] at step
    rw [odds_next,step] at last
    simp only [oddUpdate,even,if_true,Nat.add_zero] at last
    have even2 : (shortcut^[d]) n%2=0 := by split_ifs at last <;> omega
    rw [show d=d-1+1 by omega,Function.iterate_succ_apply',shortcut,if_pos even] at even2
    have forbid := no_double (r:=d-3) fail
    rw [show d-3+2=d-1 by omega] at forbid
    exact forbid rise (by omega)

private theorem guarded {d x : ℕ} (h : ∀ i, i≤d → i≤odds i x + 1) : single d x=true := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [single,ih (fun i hi => h i (by omega)),Bool.true_and,Bool.not_eq_true',decide_eq_false_iff_not]
    rintro ⟨_,_,e⟩
    have := h _ le_rfl
    omega

private theorem tip_pass {d : ℕ} (lo : 5≤d) :
    odds d (tip d)=d-1 ∧ passes d (tip d)=true ∧ single d (tip d)=true := by
  obtain ⟨up,even⟩ := tip_run d
  have last := odds_next (d-1) (tip d)
  rw [Nat.sub_add_cancel (by omega : 1≤d),score_rise up] at last
  simp only [oddUpdate,even,if_true,Nat.add_zero] at last
  have rise (i : ℕ) (lt : i<d) : odds i (tip d)=i :=
    score_rise (fun j hj => up j (by omega))
  refine ⟨last,pass_iff.mpr ?_,guarded ?_⟩
  · intro i pos le
    unfold aboveLine
    rcases le.eq_or_lt with rfl|lt
    · omega
    · rw [rise i lt]
      omega
  · intro i le
    rcases le.eq_or_lt with rfl|lt
    · omega
    · rw [rise i lt]
      omega

def weight (d : ℕ) (f : ℕ → ℕ) (x : ℕ) := if single d x then weightAt d f x else 0

private theorem split_weight (d x : ℕ) (small : x<2^d) (f : ℕ → ℕ) :
    weight (d+1) f x + weight (d+1) f (2^d+x) +
      (if 5≤d ∧ tip d=x then f (d-1) else 0) = weight d (fork (d+1) f) x := by
  have eq : 2^d+x ≡ x [MOD 2^d] := by
    rw [Nat.add_comm]
    simpa only [Nat.mul_one] using (show x+2^d*1 ≡ x [MOD 2^d] from Nat.add_mul_mod_self_left _ _ _)
  have mod : (2^d+x)%2^d=x := (show (2^d+x)%2^d=x%2^d from eq).trans (Nat.mod_eq_of_lt small)
  by_cases banned : 5≤d ∧ tip d=x
  · obtain ⟨lo,rfl⟩ := banned
    obtain ⟨score,pass,one⟩ := tip_pass lo
    have line : aboveLine (d+1) (d-1) := by unfold aboveLine;omega
    rcases next_counts d (tip d) with ⟨a,b⟩|⟨a,b⟩ <;>
      simp [weight,single,single_equal eq,mod,Nat.mod_eq_of_lt small,lo,a,b,one,weightAt,
        passes_equal eq,passes,pass,score,fork,keep,line,Nat.add_comm]
  · have skip : ¬(5≤d ∧ x=tip d) := fun h => banned ⟨h.1,h.2.symm⟩
    have old (y : ℕ) (hr : y%2^d=x) : single (d+1) y=single d y := by
      have no : ¬(5≤d ∧ y%2^d=tip d ∧ odds (d+1) y=d-1) := fun h => skip ⟨h.1,hr.symm.trans h.2.1⟩
      rw [single,decide_eq_false no];simp
    rw [if_neg banned,Nat.add_zero,weight,weight,weight,old x (Nat.mod_eq_of_lt small),old _ mod,single_equal eq]
    split <;> simp only [pair,Nat.add_zero]

def tally : ℕ → List ℕ → ℕ
  | 0,w => lookup w 0
  | d+1,w => tally d ((List.range (d+1)).map (fork (d+1) (lookup w))) -
      (if 5≤d then lookup w (d-1) else 0)

theorem tally_correct (d : ℕ) (w : List ℕ) :
    tally d w = ∑ x ∈ range (2^d), weight d (lookup w) x := by
  induction d generalizing w with
  | zero => rw [tally,pow_zero,Finset.sum_range_one];rfl
  | succ d ih =>
    rw [tally,ih,pow_succ 2 d,Nat.mul_two,Finset.sum_range_add,←Finset.sum_add_distrib]
    have correction : ∑ x ∈ range (2^d), (if 5≤d ∧ tip d=x then lookup w (d-1) else 0) =
        (if 5≤d then lookup w (d-1) else 0) := by
      by_cases lo : 5≤d
      · simp [lo,tip_lt]
      · simp [lo]
    suffices eq : ∑ x ∈ range (2^d), weight d (lookup ((List.range (d+1)).map
        (fork (d+1) (lookup w)))) x =
        (∑ x ∈ range (2^d), (weight (d+1) (lookup w) x + weight (d+1) (lookup w) (2^d+x))) +
        (if 5≤d then lookup w (d-1) else 0) by rw [eq,Nat.add_sub_cancel]
    rw [←correction,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [split_weight d x (mem_range.mp hx),weight,weight,weightAt,weightAt]
    have small : odds d x < d+1 := Nat.lt_succ_of_le (count_le _ _)
    rw [entry _ small]

def kept (d : ℕ) := (gate d).filter fun x => single d x=true

theorem count_kept (d : ℕ) :
    (kept d).card=tally d (List.replicate (d+1) 1) := by
  rw [kept,gate,Finset.filter_filter,card_filter,tally_correct]
  refine Finset.sum_congr rfl ?_
  intro x _
  have small : odds d x<d+1 := Nat.lt_succ_of_le (count_le _ _)
  rw [weight,weightAt,initial d small]
  split_ifs <;> simp_all

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem binary_count : (kept 68).card=303288025875529563 := by
  rw [count_kept]
  decide +kernel

end CollatzMarks.RunPair
