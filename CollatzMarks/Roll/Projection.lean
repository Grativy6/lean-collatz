import CollatzMarks.Roll.LateSwap
import CollatzMarks.Sparse

/-! A bounded-residue prefilter for the coordinator's unbounded exit decoder.
Even the long-run ambiguity has a finite certificate when the test rejects. -/
namespace CollatzMarks.ExitScore

open Finset Thin RunPair
open private score_rise from CollatzMarks.RunGate
open private odd_split to_short from CollatzMarks.RisingPrice
open private odds_next loop_count from CollatzMarks.Thin
open private residue_odds from CollatzMarks.GateCount
open private count_le from CollatzMarks.Window

/-- One shortcut beyond 18q+13 the state is 27q+20. -/
theorem score {q n r : ℕ} (source : Origin.Source q n r) (L : ℕ) :
    odds (L+(r+4)) n = (r+3)+odds L (27*q+20) := by
  obtain ⟨_,up,last,cross,_⟩ := Origin.replay (Origin.unique source)
  have prefixCount : odds (r+4) n=r+3 := by
    rw [show r+4=r+3+1 by omega,odds_next,cross]
    rw [show r+3=r+2+1 by omega,odds_next,last,score_rise up]
    simp only [oddUpdate]
    split_ifs <;> omega
  have after : (shortcut^[r+4]) n = 27*q+20 := by
    rw [show r+4=r+3+1 by omega,Function.iterate_succ_apply',cross,shortcut]
    split <;> omega
  have split : odds (L+(r+4)) n =
      odds (r+4) n + odds L ((shortcut^[r+4]) n) := odd_split _ _ _
  rw [split,prefixCount,after]

def test (b q : ℕ) := 3^(b+1) ∣ 4*q+3 ∨ 39*b < odds (64*b) (27*q+20)
instance (b q : ℕ) : Decidable (test b q) := by unfold test;infer_instance

def admits (b q : ℕ) := PairGate.active q ∧ test b q
instance (b q : ℕ) : Decidable (admits b q) := by unfold admits;infer_instance

/-- A negative answer excludes this exact input at the specified depth.
The test does not compute the original start, or assume that the run is short. -/
theorem projection {b q : ℕ} (pos : 0<b) (h : Exit.Pass (65*b+4) q) : admits b q := by
  have src := (Origin.exact_source _ _ _).mp (Exit.read_source h)
  let r := Exit.excess q
  refine ⟨h.1,?_⟩
  by_cases long : b+1≤r
  · obtain ⟨_,u,e,_⟩ := src
    exact Or.inl (e.symm ▸ (show 3^(b+1) ∣ 3^r*u from
      (pow_dvd_pow _ long).trans (dvd_mul_right _ _)))
  have earlier := Exit.earlier (i:=64*b+(r+4)) h (by omega)
  have high := Guards.high_score (by omega : 0<64*b+(r+4)) earlier.2.2.2.2
  unfold Guards.enough at high
  rw [score src] at high
  unfold r at *
  exact Or.inr (by omega)

private def heavy (b : ℕ) :=
  (range (2^(64*b))).filter fun y => 39*b < odds (64*b) y

private theorem mass_bound (b : ℕ) : 2^(39*b+1)*(heavy b).card ≤ 3^(64*b) := by
  rw [← Sparse.mass]
  have sub : heavy b ⊆ range (2^(64*b)) := filter_subset _ _
  calc
    _ = ∑ _y ∈ heavy b, 2^(39*b+1) := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    _ ≤ ∑ y ∈ heavy b, 2^(odds (64*b) y) := by
      apply sum_le_sum
      intro y hy
      exact Nat.pow_le_pow_right (by decide) (mem_filter.mp hy).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

private theorem heavy_bound {b : ℕ} (pos : 0<b) :
    2^(b+1)*(heavy b).card < 2^(64*b) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(39*b+1))
  calc
    _ = 2^(b+1)*(2^(39*b+1)*(heavy b).card) := Nat.mul_left_comm _ _ _
    _ ≤ 2^(b+1)*3^(64*b) := Nat.mul_le_mul_left _ (mass_bound b)
    _ < 2^(b+1)*(2^102)^b := by
      rw [pow_mul 3]
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide +kernel) pos.ne')
        (Nat.two_pow_pos _)
    _ = _ := by rw [←pow_mul,←pow_add,←pow_add];congr 1;omega

def period (b : ℕ) := 2^(64*b)*3^(b+1)
def kept (b : ℕ) := (range (period b)).filter (admits b)

private def code (b q : ℕ) := ((27*q+20)%2^(64*b),(4*q+3)%3^(b+1))

private theorem same_code (b q p : ℕ) :
    code b q = code b p ↔ q ≡ p [MOD period b] := by
  have cop := ((by decide : Nat.Coprime 2 3).pow_left (64*b)).pow_right (b+1)
  rw [code,code,Prod.mk.injEq,period,←Nat.modEq_and_modEq_iff_modEq_mul cop]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 27).pow_left _)
      (Nat.ModEq.add_right_cancel' 20 u),
      Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 4).pow_left _)
      (Nat.ModEq.add_right_cancel' 3 v)⟩
  · rintro ⟨u,v⟩
    exact ⟨(u.mul_left 27).add_right 20,(v.mul_left 4).add_right 3⟩

theorem periodic {b : ℕ} (big : 3≤b) (q : ℕ) :
    admits b q ↔ admits b (q%period b) := by
  have div : 10368 ∣ period b := by
    rw [show 10368 = 2^7*3^4 by decide,period]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
  have eq := Prod.mk.inj ((same_code b _ _).mpr (Nat.mod_modEq q (period b)))
  rw [admits,admits,PairGate.active_period q,PairGate.active_period (q%period b),
    Nat.mod_mod_of_dvd q div]
  have es : odds (64*b) (27*(q%period b)+20)=odds (64*b) (27*q+20) := by
    rw [←residue_odds (64*b) (27*(q%period b)+20),
      ←residue_odds (64*b) (27*q+20),eq.1]
  have ev : (4*(q%period b)+3)%3^(b+1)=(4*q+3)%3^(b+1) := eq.2
  rw [test,test,Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,ev,es]

private theorem count_bound (b : ℕ) :
    (kept b).card ≤ 2^(64*b)+(heavy b).card*3^(b+1) := by
  let D := 2^(64*b)
  let C := 3^(b+1)
  let cases := ((range D) ×ˢ ({0} : Finset ℕ)) ∪ (heavy b ×ˢ range C)
  have le : (kept b).card ≤ cases.card := by
    apply card_le_card_of_injOn (code b)
    · intro q hq
      have ok := (mem_filter.mp hq).2.2
      have hb : (27*q+20)%D ∈ range D := mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
      rcases ok with deep|high
      · exact mem_union.mpr (Or.inl (mem_product.mpr
          ⟨hb,mem_singleton.mpr (Nat.mod_eq_zero_of_dvd deep)⟩))
      · exact mem_union.mpr (Or.inr (mem_product.mpr
          ⟨mem_filter.mpr ⟨hb,by dsimp [code];rw [residue_odds];exact high⟩,
           mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide : 0<3)))⟩))
    · intro x hx y hy eq
      exact ((same_code b x y).mp eq).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
  have price := le.trans (card_union_le _ _)
  simpa only [card_product,card_range,card_singleton,mul_one,D,C] using price

/-- Strict fraction of all q residues. Count the union by an upper
bound so there is no assumption that the two tests are independent. -/
theorem fraction {b : ℕ} (pos : 0<b) : 2^b*(kept b).card < period b := by
  let D := 2^(64*b)
  let C := 3^(b+1)
  have first : 2^(b+1)*D ≤ D*C := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have second : 2^(b+1)*((heavy b).card*C) < D*C := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (heavy_bound pos) (Nat.pow_pos (by decide))
  have both := (Nat.mul_le_mul_left (2^(b+1)) (count_bound b)).trans_lt (by
    rw [Nat.mul_add]
    exact Nat.add_lt_add_of_le_of_lt first second)
  rw [pow_succ',Nat.mul_assoc] at both
  change 2*(2^b*(kept b).card) < period b + period b at both
  omega

/-- After the prefilter, a separate schedule certificate can still
remove a hit. Both reductions retain the original implication direction. -/
theorem transfer_iff {b : ℕ} (pos : 0<b) :
    CollatzTarget ↔ ∀ q, admits b q → ¬LateSwap.Scheduled q →
      ReachesOne (3*q+2) → ReachesOne (18*q+13) := by
  constructor
  · exact fun all q _ _ _ => all _ (by omega)
  · intro tests
    apply (LateSwap.reduced (fun _ => 65*b+4)).mpr
    exact fun q pass => tests q (projection pos pass)

/-- The period is fixed before q is supplied. Only the indicated bits and
the ternary remainder are needed to decide membership. -/
theorem residue_iff {b : ℕ} (big : 3≤b) :
    CollatzTarget ↔ ∀ q, q%period b ∈ kept b →
      ReachesOne (3*q+2) → ReachesOne (18*q+13) := by
  have pos : 0 < period b := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
  constructor
  · exact fun all q _ _ => all _ (by omega)
  · intro tests
    apply (transfer_iff (b:=b) (by omega)).mpr
    intro q ok _ yes
    exact tests q (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pos),
      (periodic big _).mp ok⟩) yes

theorem fixed_obstruction (no : ¬CollatzTarget) :
    ∃ q, ReachesOne (3*q+2) ∧ ¬ReachesOne (18*q+13) ∧
      ¬LateSwap.Scheduled q ∧ ∀ b : ℕ, 0<b → admits b q := by
  rw [LeastUnitFailure.iff_none] at no
  push Not at no
  obtain ⟨n,fail⟩ := no
  obtain ⟨q,_,all,yes,bad⟩ := Exit.obstruction fail
  exact ⟨q,yes,bad,fun hit => bad ((LateSwap.cleared hit).reachesOne_iff.mpr yes),
    fun _ pos => projection pos (all _)⟩

/-- If the left side converges it eventually fails both new tests.
The bound uses a supplied hitting time, not an unproved global cutoff. -/
theorem eventually_out {q : ℕ} (done : ReachesOne (18*q+13)) :
    ∃ B, ∀ b≥B, ¬test b q := by
  have after : shortcut (18*q+13) = 27*q+20 := by rw [shortcut];split <;> omega
  obtain ⟨i,hi⟩ := visits_shortcut (18*q+13)
  have finish := (reachesOne_iterate_iff _ i).mpr done
  rw [hi,after] at finish
  obtain ⟨t,ht⟩ := finish
  obtain ⟨u,hit,_⟩ := to_short (by decide : 1%2=1) ht
  refine ⟨4*q+3+u,fun b late => ?_⟩
  rintro (deep|high)
  · have large : 4*q+3 < 3^(b+1) := lt_trans (by omega : 4*q+3 < b+1)
      (Nat.lt_pow_self (by decide : 1<3))
    exact large.not_ge (Nat.le_of_dvd (by omega) deep)
  · have split := odd_split u (64*b-u) (27*q+20)
    rw [Nat.sub_add_cancel (by omega : u≤64*b),hit] at split
    have even := (loop_count (64*b-u)).1
    have cap := count_le u (27*q+20)
    unfold odds at even high
    omega


theorem exit_iff : CollatzTarget ↔
    ∀ q, PairGate.active q → ReachesOne (3*q+2) → ∃ b : ℕ, 3≤b ∧ ¬test b q := by
  constructor
  · intro all q _ _
    obtain ⟨B,later⟩ := eventually_out (q:=q) (all _ (by omega))
    exact ⟨B+3,by omega,later _ (by omega)⟩
  · intro exits
    by_contra bad
    obtain ⟨q,yes,_,_,live⟩ := fixed_obstruction bad
    obtain ⟨b,large,out⟩ := exits q (live 3 (by decide)).1 yes
    exact out (live b (by omega)).2

/-- The finite prefilter really does have surviving examples. Their
first common ordinary meeting can be later than any chosen budget. -/
theorem early_survivor (b H B : ℕ) :
    ∃ q≥B, (∀ i, 0 < i → i ≤ b → admits i q) ∧ LateSwap.Scheduled q ∧
      ReachesOne (3*q+2) ∧ ReachesOne (18*q+13) ∧
      (∀ i ≤ H, ∀ j ≤ H, Roll.atLeft q i≠Roll.atRight q j) ∧ ∃ d, ¬test d q := by
  obtain ⟨q,high,_,live,sched,yes,done,late,_⟩ := LateSwap.delayed (65*b+4) H B
  obtain ⟨D,finish⟩ := eventually_out (q:=q) done
  exact ⟨q,high,fun i pos small => projection pos (live _ (by omega)),sched,
    yes,done,late,D,finish D le_rfl⟩

theorem at_sixty : admits 4 60 ∧ ¬admits 5 60 := by decide +kernel

end CollatzMarks.ExitScore
