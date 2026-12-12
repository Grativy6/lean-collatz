import CollatzMarks.CycleGate

/-! Count the bounded set of potential minima by transporting the
condition to parity prefixes. All prefixes share one rational barrier. -/

namespace CollatzMarks.Cycle
open Thin Finset
open private odds_next from CollatzMarks.Thin
open private count_le profile_shift profile_end from CollatzMarks.Window

def aboveLine (d u : ℕ) : Prop := 6586818670*d < 10439860591*u
instance (d u : ℕ) : Decidable (aboveLine d u) := by unfold aboveLine; infer_instance

def passes : ℕ → ℕ → Bool
  | 0, _ => true
  | d+1, n => passes d n && decide (aboveLine (d+1) (odds (d+1) n))

theorem pass_iff {d n : ℕ} : passes d n=true ↔
    ∀ i, 0 < i → i ≤ d → aboveLine i (odds i n) := by
  induction d with
  | zero => exact ⟨fun _ i pos le => False.elim (by omega),fun _ => rfl⟩
  | succ d ih =>
    rw [passes,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨old,last⟩ i pos le
      by_cases small : i≤d
      · exact old i pos small
      · rwa [show i=d+1 by omega]
    · intro all
      exact ⟨fun i hi le => all i hi (by omega),all _ (by omega) le_rfl⟩

private theorem residue_odds (i x : ℕ) : odds i (x%2^i)=odds i x := by
  have h := profile_shift i (x/2^i) (x%2^i)
  rw [Nat.add_comm,Nat.mod_add_div] at h
  unfold odds
  rw [h]

private theorem passes_equal {d x y : ℕ} (eq : x ≡ y [MOD 2^d]) :
    passes d x=passes d y := by
  have same (i : ℕ) (hi : i ≤ d) : odds i x=odds i y := by
    rw [←residue_odds i x,←residue_odds i y]
    exact congrArg (odds i) (show x%2^i=y%2^i from eq.of_dvd (pow_dvd_pow _ hi))
  apply Bool.eq_iff_iff.mpr
  rw [pass_iff,pass_iff]
  exact ⟨fun h i pos le => by rw [←same i le];exact h i pos le,
    fun h i pos le => by rw [same i le];exact h i pos le⟩

private theorem next_counts (d x : ℕ) :
    let u := odds d x
    (odds (d+1) x=u ∧ odds (d+1) (2^d+x)=u+1) ∨
      (odds (d+1) x=u+1 ∧ odds (d+1) (2^d+x)=u) := by
  have eq := profile_shift d 1 x
  rw [Nat.mul_one,Nat.mul_one] at eq
  have step : (shortcut^[d]) (2^d+x)=3^(odds d x)+(shortcut^[d]) x := by
    rw [←profile_end d (2^d+x),eq,profile_end]
    rfl
  have cost : odds d (2^d+x)=odds d x := by unfold odds;rw [eq]
  have odd : 3^(odds d x)%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  dsimp only
  rw [odds_next, odds_next d (2^d+x), step, cost]
  unfold oddUpdate
  split_ifs <;> omega

def weightAt (d : ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  if passes d x then f (odds d x) else 0

def keep (d : ℕ) (f : ℕ → ℕ) (u : ℕ) := if aboveLine d u then f u else 0

def fork (d : ℕ) (f : ℕ → ℕ) (u : ℕ) := keep d f u + keep d f (u+1)

private theorem pair (d x : ℕ) (f : ℕ → ℕ) :
    weightAt (d+1) f x + weightAt (d+1) f (2^d+x) = weightAt d (fork (d+1) f) x := by
  have eq : 2^d+x ≡ x [MOD 2^d] := by
    rw [Nat.add_comm]
    simpa only [Nat.mul_one] using (show x+2^d*1 ≡ x [MOD 2^d] from Nat.add_mul_mod_self_left _ _ _)
  have old := passes_equal eq
  cases h : passes d x with
  | false => simp [weightAt,passes,old,h]
  | true =>
    rcases next_counts d x with ⟨a,b⟩|⟨a,b⟩
    · simp [weightAt,passes,old,h,a,b,fork,keep]
    · rw [Nat.add_comm (weightAt _ _ _)]
      simp [weightAt,passes,old,h,a,b,fork,keep]

def lookup (w : List ℕ) (j : ℕ) := w[j]?.getD 0

def count : ℕ → List ℕ → ℕ
  | 0,w => lookup w 0
  | d+1,w => count d ((List.range (d+1)).map (fork (d+1) (lookup w)))

private theorem entry (f : ℕ → ℕ) {d i : ℕ} (h : i < d) :
    lookup ((List.range d).map f) i = f i := by
  rw [lookup,List.getElem?_map,List.getElem?_range h]
  rfl

private theorem initial (d : ℕ) {i : ℕ} (h : i<d+1) :
    lookup (List.replicate (d+1) 1) i=1 := by
  rw [lookup,List.getElem?_replicate,if_pos h];rfl

theorem count_correct (d : ℕ) (w : List ℕ) :
    count d w = ∑ x ∈ range (2^d), weightAt d (lookup w) x := by
  induction d generalizing w with
  | zero => rw [count,pow_zero,Finset.sum_range_one]; rfl
  | succ d ih =>
    rw [count,ih,pow_succ 2 d,Nat.mul_two,Finset.sum_range_add,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [pair,weightAt,weightAt]
    have small : odds d x < d+1 := Nat.lt_succ_of_le (count_le _ _)
    rw [entry _ small]

def gate (d : ℕ) := (range (2^d)).filter fun x => passes d x=true

theorem count_gate (d : ℕ) :
    (gate d).card = count d (List.replicate (d+1) 1) := by
  rw [gate,Finset.card_filter,count_correct]
  refine Finset.sum_congr rfl ?_
  intro x _
  have small : odds d x<d+1 := Nat.lt_succ_of_le (count_le _ _)
  rw [weightAt,initial d small]


noncomputable def potential : Finset ℕ := by
  classical
  exact (Finset.range (sweep+1)).filter Candidate

theorem potential_iff (x : ℕ) : x ∈ potential ↔ Candidate x := by
  classical
  rw [potential,Finset.mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.2.1),h⟩⟩

/-- There is room for at most one positive minimum after the binary
residue and the class modulo three have been selected. -/
theorem at_most_one {x y : ℕ} (cx : Candidate x) (cy : Candidate y)
    (same : x%2^68=y%2^68) : x=y := by
  obtain ⟨hx,ux,rx,_⟩ := cx
  obtain ⟨hy,uy,ry,_⟩ := cy
  have rx3 : x%3 = 1 := by rw [←Nat.mod_mod_of_dvd x (by decide : 3 ∣ 12),rx]
  have ry3 : y%3 = 1 := by rw [←Nat.mod_mod_of_dvd y (by decide : 3 ∣ 12),ry]
  have eq : x ≡ y [MOD 2^68*3] :=
    (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 3).pow_left 68)).mp
      ⟨same,rx3.trans ry3.symm⟩
  have low : x-2^71 ≡ y-2^71 [MOD 2^68*3] := Nat.ModEq.sub_right hx.le hy.le eq
  have room : sweep - 2^71 < 2^68*3 := by decide +kernel
  have h := low.eq_of_lt_of_lt
    (lt_of_le_of_lt (Nat.sub_le_sub_right ux _) room)
    (lt_of_le_of_lt (Nat.sub_le_sub_right uy _) room)
  exact (Nat.sub_add_cancel hx.le).symm.trans
    ((congrArg (fun a => a+2^71) h).trans (Nat.sub_add_cancel hy.le))

theorem gate_bound : potential.card ≤ (gate 68).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun x => x%2^68)
  · intro x hx
    have test : passes 68 x=true := pass_iff.mpr ((potential_iff x).mp hx).2.2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
    have same : x%2^68 ≡ x [MOD 2^68] := Nat.mod_modEq _ _
    exact (passes_equal same).trans test
  · intro x hx y hy h
    exact at_most_one ((potential_iff _).mp hx) ((potential_iff _).mp hy) h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem gate_count : (gate 68).card=364249198012174112 := by
  rw [count_gate]
  decide +kernel

theorem potential_size : potential.card ≤ 364249198012174112 :=
  gate_bound.trans_eq gate_count

theorem few_remaining : 6400*potential.card < 2^71 :=
  (Nat.mul_le_mul_left _ potential_size).trans_lt (by decide)

/-- The only remaining test for this reduction is a genuine descent.
The finite-set bound is not itself evidence of descent. -/
theorem from_tests (floor : Floor (2^71))
    (tests : ∀ x ∈ potential, ∃ j, (shortcut^[j]) x < x) {n p : ℕ}
    (hn : 2<n) (hp : 0<p) (cycle : (shortcut^[p]) n=n) : 217976794617 ≤ p :=
  period_of_clear floor (fun x h => tests x ((potential_iff x).mpr h)) hn hp cycle

end CollatzMarks.Cycle
