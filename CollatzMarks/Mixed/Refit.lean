import CollatzMarks.Mixed.Twin
import CollatzMarks.Mixed.Columns

/-! Replace the old per-row allowance only where a new proof rules
out a complete binary row or both children of individual labels. -/
namespace CollatzMarks.Quarter.Refit
open Mixed

def cap (r cost : ℕ) :=
  if r=337919 then 0 else
  if r=372735 then 1107 else
  if r=375807 then 1108 else cost

def tariff : List ℕ → List Block → ℕ
  | r::rs,w::ws => cap r w.cap + tariff rs ws
  | _,_ => 0

def retain (p : ℕ × ℕ) := keep p.1 p.2

variable {ts rs : List ℕ} {ws : List Block}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem prices :
    (Split.columns.filter (keep 337919)).length=0 ∧
    (Split.columns.filter (keep 372735)).length=1107 ∧
    (Split.columns.filter (keep 375807)).length=1108 := by
  decide +kernel

theorem row_cost (r : ℕ) (w : Block) (ok : priced Split.columns w) :
    ((w.left Split.columns).filter (keep r)).length ≤ cap r w.cap := by
  have le : ((w.left Split.columns).filter (keep r)).length ≤
      (Split.columns.filter (keep r)).length :=
    (List.Sublist.filter (keep r) (show List.Sublist (w.left Split.columns) Split.columns from
      List.filter_sublist)).length_le
  unfold cap
  split
  · subst r;exact le.trans prices.1.le
  split
  · subst r;exact le.trans prices.2.1.le
  split
  · subst r;exact le.trans prices.2.2.le
  exact (List.length_filter_le _ _).trans ok

theorem cost (ok : ∀ w ∈ ws, priced Split.columns w) :
    ((pairs Split.columns rs ws).filter retain).length≤tariff rs ws := by
  induction rs generalizing ws with
  | nil => simp [pairs,tariff]
  | cons r rs ih =>
    cases ws with
    | nil => simp [pairs,tariff]
    | cons w ws =>
      rw [pairs,List.filter_append,List.length_append,List.filter_map,List.length_map,tariff]
      exact Nat.add_le_add (row_cost r w (ok w (by simp))) (ih (fun p hp => ok p (by simp [hp])))

def admitted (ws : List Block) (n : ℕ) :=
  Split.allowed 18 7 12 ws n ∧ keep (n/2%524288) (n/2%2187)=true

instance (ws : List Block) (n : ℕ) : Decidable (admitted ws n) := by
  unfold admitted;infer_instance

def pool (ws : List Block) :=
  (Finset.range (IntervalMap.period 19 7)).filter (admitted ws)

theorem coverage {n : ℕ} (bad : IntervalMap.First n)
    (valid : aligned 19 7 1607 (Split.both 18 (PairArrival.rows 18)) ws=true) :
    admitted ws n := by
  refine ⟨Split.required (b:=18) bad valid 12,?_⟩
  obtain ⟨k,fail,rfl⟩ := IntervalMap.first_minimum.mp bad
  rw [Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact necessary fail

theorem enough (valid : aligned 19 7 1607 (Split.both 18 (PairArrival.rows 18)) ws=true) :
    CollatzTarget ↔ ∀ n>8957952, admitted ws n → IntervalMap.Good n := by
  refine ⟨fun all n hn _ => .inl (all _ (by omega)),?_⟩
  intro rule
  apply IntervalMap.first_iff.mpr
  intro n bad
  obtain ⟨x,fail,rfl⟩ := IntervalMap.first_minimum.mp bad
  exact bad.bad (rule _ (by have := fail.large;omega) (coverage bad valid))

theorem bound (cols : PairArrival.addresses 7 12=Split.columns)
    (ok : ∀ w ∈ ws, priced Split.columns w) :
    (pool ws).card ≤ tariff (Split.both 18 (PairArrival.rows 18)) ws := by
  let f := fun n : ℕ => (n/2%2^19,n/2%3^7)
  let labels := pairs Split.columns (Split.both 18 (PairArrival.rows 18)) ws
  have mem (n : ℕ) (hn : n∈pool ws) : f n ∈ (labels.filter retain).toFinset := by
    obtain ⟨_,⟨_,tag⟩,good⟩ := Finset.mem_filter.mp hn
    rw [cols] at tag
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨tag,good⟩)
  have inj : Set.InjOn f (↑(pool ws)) := by
    intro n hn m hm eq
    obtain ⟨ln,⟨en,_⟩,_⟩ := Finset.mem_filter.mp hn
    obtain ⟨lm,⟨em,_⟩,_⟩ := Finset.mem_filter.mp hm
    rw [Finset.mem_range] at ln lm
    have cop := ((by decide : Nat.Coprime 2 3).pow_left 19).pow_right 7
    have same := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      (show n/2 ≡ m/2 [MOD 2^19] ∧ n/2 ≡ m/2 [MOD 3^7] from Prod.mk.inj eq)
    unfold IntervalMap.period at ln lm
    have := same.eq_of_lt_of_lt (by omega) (by omega)
    omega
  exact (Finset.card_le_card_of_injOn f mem inj).trans
    ((List.toFinset_card_le _).trans (cost ok))

end CollatzMarks.Quarter.Refit
