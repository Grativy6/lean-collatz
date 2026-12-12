import CollatzMarks.Roll.JointCut

/-! Test the old binary rules before counting any new parent. -/
namespace CollatzMarks.TernaryPrice.Count
open Guards Mode Thin Finset PrefixCut
open private pass_of_live two_more from CollatzMarks.Roll.JointCut
open private tip tip_lt tip_run score_rise from CollatzMarks.RunGate
open private odds_next from CollatzMarks.Thin
open private count_le from CollatzMarks.Window
open private residue_odds from CollatzMarks.GateCount

private theorem carry_initial {r n : ℕ} (rise : RunPair.Rising n r) (pos : 0<r) :
    Guards.read 9 n r=carry := by
  induction r with
  | zero => omega
  | succ r ih =>
    have bit : oddUpdate ((shortcut^[r]) n)=1 := by simp [oddUpdate,rise r (by omega)]
    have prior : RunPair.Rising n r := fun i hi ↦ rise i (by omega)
    rw [Guards.read,bit,score_rise prior]
    by_cases start : r=0
    · rw [start,Guards.read];decide
    have ok : enough (r+1) (r+1) := by unfold enough;omega
    rw [ih prior (by omega),step.eq_def,if_neg (by simp [ok]),if_pos rfl,
        onOdd,if_pos (.inl rfl)]

/-- The later guard also enforces the original first-run restriction.
This is a binary statement, independent of a convergence premise. -/
theorem first_run {n d : ℕ} (ok : Guards.read 9 n d≠out) : RunPair.single d n=true := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have prev := previous_live (Nat.le_succ d) ok
    rw [RunPair.single,ih prev,Bool.true_and,Bool.not_eq_true',decide_eq_false_iff_not]
    rintro ⟨lo,code,last⟩
    have eq : n ≡ tip d [MOD 2^d] :=
      code.trans (Nat.mod_eq_of_lt (tip_lt d)).symm
    have same := (Carry.same_iff _ _ _).mpr eq
    obtain ⟨up,e⟩ := tip_run d
    have rise : RunPair.Rising n (d-1) := fun j hj ↦ (same j (by omega)).trans (up j hj)
    have zero : oddUpdate ((shortcut^[d-1]) n)=0 := by simp [oddUpdate,(same (d-1) (by omega)).trans e]
    have score := odds_next (d-1) n
    rw [Nat.sub_add_cancel (by omega : 1≤d),score_rise rise,zero,Nat.add_zero] at score
    rw [odds_next,score] at last
    have bit : oddUpdate ((shortcut^[d]) n)=0 := by omega
    have wait : Guards.read 9 n d=odd := by
      have ph := carry_initial rise (by omega)
      have defn := Guards.read.eq_2 9 n (d-1)
      rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤d),zero,ph,step.eq_def] at defn
      split at defn
      · contradiction
      · exact defn
    apply ok
    rw [Guards.read,bit,wait,step.eq_def]
    split <;> rfl

def strong (d : ℕ) := (range (2^d)).filter fun x ↦ Guards.read 9 x d=free ∧ 43≤odds d x

def usable (d : ℕ) := (strong d).filter fun x ↦ ¬paired x

private theorem next_free {t k : ℕ} (lim : t<66) (lo : 43≤k) (hi : k≤t)
    (b : ℕ) : step 9 t k b free=free := by
  have ok : enough (t+1) (k+b) := by unfold enough;omega
  have left := Nat.pow_le_pow_right (by decide : 0<3) lo
  have right := Nat.pow_le_pow_right (by decide : 0<2) (show t≤65 by omega)
  have size : Guards.blocks k=1 := by unfold Guards.blocks;omega
  have no : below t k 9=false := by
    rw [below,size,decide_eq_false_iff_not];norm_num at left right ⊢;omega
  have no' : below t k (2*9)=false := by
    rw [below,size,decide_eq_false_iff_not];norm_num at left right ⊢;omega
  rw [step.eq_def,if_neg (by simp [ok])]
  split
  · simp [onOdd,no,no']
  · rfl

private theorem more {n d t : ℕ} (mode : Guards.read 9 n d=free)
    (large : 43≤odds d n) (room : d≤t) (lim : t≤66) :
    Guards.read 9 n t=free ∧ 43≤odds t n := by
  induction room with
  | refl => exact ⟨mode,large⟩
  | step h ih =>
    obtain ⟨prior,score⟩ := ih (by omega)
    rw [Guards.read,prior,next_free (by omega) score (count_le _ _),odds_next]
    exact ⟨rfl,by omega⟩

private theorem extend {n x d : ℕ} (mem : x ∈ strong d)
    (lim : d≤66) (same : n%2^d=x) : Guards.read 9 n 68≠out := by
  obtain ⟨_,h,many⟩ := mem_filter.mp mem
  subst x
  rw [residue_odds] at many
  have base := (read_equal 9 (Nat.mod_modEq n (2^d))).symm.trans h
  obtain ⟨warm,price⟩ := more base many lim le_rfl
  exact two_more (x:=n%2^66) rfl ((read_equal 9 (Nat.mod_modEq n (2^66))).trans warm)
    (by rw [residue_odds];exact price)

noncomputable abbrev old := pending.filter (fun n ↦ ¬paired n)

/-- Every exhibited integer is an actual member of the earlier joint test. -/
theorem admitted {n x d : ℕ} (mem : x ∈ usable d) (dep : 18≤d) (lim : d≤66)
    (same : n%2^d=x) (low : 2^71<n) (high : n≤CollatzMarks.Cycle.sweep)
    (column : n%9=1) : n ∈ old := by
  obtain ⟨yes,unpaired⟩ := mem_filter.mp mem
  have live := extend yes lim same
  have passes := pass_of_live (by decide : 68≤68) live
  have h4 : n%4=3 := by
    have early := previous_live (by decide : 2≤68) live
    have reduced := (accepted_iff (x:=n) (d:=2) (q:=9)).mpr early
    have check : ∀ a : Fin 4, a.val ∈ accepted 9 2 → a.val=3 := by decide +kernel
    exact check ⟨n%4,by omega⟩ reduced
  have no : ¬paired n := by
    unfold paired at *
    rwa [←Nat.mod_mod_of_dvd n (pow_dvd_pow 2 dep),same]
  exact mem_filter.mpr ⟨pending_iff.mpr
    ⟨⟨⟨low,high,by omega,CollatzMarks.Cycle.pass_iff.mp passes⟩,
      first_run live,.inl column⟩,live⟩,no⟩

end CollatzMarks.TernaryPrice.Count
