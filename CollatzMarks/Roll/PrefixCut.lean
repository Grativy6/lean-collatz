import CollatzMarks.UnitMinimum

/-! Two cylinders that meet a smaller unit. Count a disjoint collection
of their lifts actually present in the coordinator's remaining set.
No convergence floor is needed for the count or for the meeting. -/
namespace CollatzMarks.PrefixCut

open Thin CollatzMarks.Cycle RunPair Finset
open private pair entry passes_equal residue_odds from CollatzMarks.GateCount
open private tip tip_lt from CollatzMarks.RunGate
open private count_le from CollatzMarks.Window
open private odd_split from CollatzMarks.RisingPrice

def seed (r : ℕ) := r=183295 ∨ r=236031
instance (r : ℕ) : Decidable (seed r) := by unfold seed;infer_instance
def paired (x : ℕ) := seed (x%2^18)
instance (x : ℕ) : Decidable (paired x) := by unfold paired;infer_instance
def child (r i : ℕ) := r + 2^18*i

private theorem affine {r y z : ℕ} (a : shortcutProfile 18 r=(12,y))
    (b : shortcutProfile 16 (partner r)=(11,y))
    (p : partner (child r z)=2^16*(3*z)+partner r) :
    (collatzStep^[30]) (child r z)=(collatzStep^[27]) (partner (child r z)) := by
  have l := ordinary_profile 18 z r
  have h := ordinary_profile 16 (3*z) (partner r)
  rw [a,Nat.add_comm (2^18*z)] at l
  rw [b] at h
  rw [p]
  change (collatzStep^[18+12]) (r+2^18*z)=(collatzStep^[16+11]) (2^16*(3*z)+partner r)
  simpa only [Nat.mul_assoc,show (3:ℕ)^12=3^11*3 by decide] using
    l.trans (show (3:ℕ)^12*z+y= _ from Eq.trans (by ring : (3:ℕ)^12*z+y=3^11*(3*z)+y) h.symm)

theorem times {n : ℕ} (h : paired n) :
    (collatzStep^[30]) n=(collatzStep^[27]) (partner n) := by
  let r := n%2^18
  let z := n/2^18
  have e : n=child r z := (Nat.mod_add_div _ _).symm
  have par : partner (child r z)=2^16*(3*z)+partner r := by
    have big : 0<r := by change seed r at h;unfold seed at h;omega
    unfold partner child
    norm_num
    omega
  rw [e]
  change seed r at h
  rcases h with eq|eq
  · exact affine (y:=371594) (by rw [eq];decide +kernel) (by rw [eq];decide +kernel) par
  · exact affine (y:=478505) (by rw [eq];decide +kernel) (by rw [eq];decide +kernel) par

theorem settled {n : ℕ} (h : paired n) : Settled n := by
  have res : n%4=3 := by unfold paired seed at h;norm_num at h;omega
  obtain ⟨lo,un,_⟩ := partner_facts res
  exact Or.inr ⟨partner n,lo,by omega,30,27,times h⟩

/-- Filter just these two residue classes from the old test set. -/
noncomputable def rest := remaining.filter (fun n => ¬paired n)

theorem period_for_rest (floor : Floor (2^71)) (tests : ∀ n ∈ rest, Settled n) {n p : ℕ}
    (hn : 2<n) (hp : 0<p) (ret : (shortcut^[p]) n=n) : 217976794617 ≤ p := by
  refine RunPair.period floor ?_ hn hp ret
  intro x hx
  by_cases h : paired x
  · exact settled h
  · exact tests x (mem_filter.mpr ⟨hx,h⟩)

private def totals : ℕ → List ℕ → ℕ
  | 0,w => lookup w 12
  | t+1,w => totals t ((List.range (18+t+1)).map (fork (18+t+1) (lookup w)))

private theorem seed_ok {r : ℕ} (hr : seed r) :
    passes 18 r=true ∧ odds 18 r=12 ∧ single 18 r=true := by
  rcases hr with rfl|rfl <;> decide +kernel

/-- Same fork as GateCount, starting at the prescribed 18-bit prefix. -/
private theorem totals_correct {r : ℕ} (hr : seed r) (t : ℕ) (w : List ℕ) :
    totals t w = ∑ i ∈ range (2^t), weightAt (18+t) (lookup w) (child r i) := by
  induction t generalizing w with
  | zero =>
    obtain ⟨yes,score,_⟩ := seed_ok hr
    rw [totals,pow_zero,sum_range_one,weightAt,show child r 0=r by simp [child],
      Nat.add_zero,if_pos yes,score]
  | succ t ih =>
    rw [totals,ih,pow_succ 2 t,Nat.mul_two,sum_range_add,←sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    rw [show child r (2^t+i)=2^(18+t)+child r i by unfold child;rw [pow_add];ring,
      ←Nat.add_assoc 18 t 1,pair,weightAt,weightAt]
    have small : odds (18+t) (child r i) < 18+t+1 := Nat.lt_succ_of_le (count_le _ _)
    rw [entry _ small]

def source (r : ℕ) :=
  (range (2^48)).filter fun i => passes 66 (child r i)=true ∧ 43 ≤ odds 66 (child r i)

private def last (u : ℕ) := if 43≤u then 1 else 0

private theorem count_source {r : ℕ} (hr : seed r) :
    (source r).card = totals 48 ((List.range 67).map last) := by
  rw [source,card_filter,totals_correct hr]
  apply sum_congr rfl
  intro i _
  have small : odds 66 (child r i) < 67 := Nat.lt_succ_of_le (count_le _ _)
  rw [weightAt,entry last small]
  simp only [last]
  split_ifs <;> simp_all

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem source_size {r : ℕ} (hr : seed r) : (source r).card=2739685331344 := by
  rw [count_source hr]
  decide +kernel

private theorem single_safe {x r : ℕ} (hr : seed r) (low : x%2^18=r) :
    single 68 x=true := by
  have size : r<2^18 := by unfold seed at hr;omega
  have old : single 18 x=true := by
    have same : x ≡ r [MOD 2^18] := Eq.trans low (Nat.mod_eq_of_lt size).symm
    exact (single_equal same).trans (seed_ok hr).2.2
  have step (t : ℕ) : single (18+t) x=true := by
    induction t with
    | zero => exact old
    | succ t ih =>
      have notip : x%2^(18+t) ≠ tip (18+t) := by
        intro e
        cases t with
        | zero =>
          rw [Nat.add_zero,low] at e
          unfold tip at e
          unfold seed at hr
          omega
        | succ t =>
          have div : 2^18 ∣ 2^(18+t) := pow_dvd_pow _ (by omega)
          have small : 2^18 ∣ 2^(18+t.succ) := pow_dvd_pow _ (by omega)
          have plus : x+1 ≡ 0 [MOD 2^18] := by
            have eq : x ≡ 2^(18+t)-1 [MOD 2^(18+t.succ)] := by
              rw [Nat.ModEq,e,tip,show 18+t.succ-1=18+t by omega,Nat.mod_eq_of_lt]
              exact tip_lt (18+t.succ)
            have h := (eq.of_dvd small).add_right 1
            rw [Nat.sub_add_cancel (Nat.two_pow_pos _)] at h
            exact h.trans (Nat.modEq_zero_iff_dvd.mpr div)
          have dx := Nat.modEq_zero_iff_dvd.mp plus
          unfold seed at hr
          omega
      rw [←Nat.add_assoc,single,ih]
      simp [notip]
  exact step 50

/-- Two ternary columns fit for every selected 66-bit residue. -/
def place (x z : ℕ) := 2^71+x+2^66*((9+z-(2^71+x)%9)%9)

private theorem location {r i z : ℕ} (hr : seed r) (hi : i ∈ source r)
    (hz : z=1 ∨ z=7) :
    let n := place (child r i) z
    2^71<n ∧ n≤sweep ∧ n%9=z ∧ n%2^66=child r i ∧ n%2^18=r := by
  have bound := mem_range.mp (mem_filter.mp hi).1
  have small : 0<child r i ∧ child r i<2^66 := by
    unfold child
    unfold seed at hr
    norm_num at bound ⊢
    omega
  have addr : child r i%2^18=r := by
    rw [child,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
    unfold seed at hr
    omega
  let n := place (child r i) z
  have low : n%2^66=child r i := by
    unfold n place
    rw [Nat.add_mul_mod_self_left]
    norm_num at small ⊢
    omega
  have rem : n%2^18=r := by
    rw [←Nat.mod_mod_of_dvd n (by decide : 2^18 ∣ 2^66),low,addr]
  refine ⟨?_,?_,?_,low,rem⟩
  · unfold place;omega
  · unfold place sweep
    norm_num at small ⊢
    omega
  · unfold place
    norm_num
    omega

private theorem extend {x n : ℕ} (low : n%2^66=x) (yes : passes 66 x=true)
    (score : 43≤odds 66 x) : passes 68 n=true := by
  subst x
  have first : passes 66 n=true := (passes_equal (Nat.mod_modEq n (2^66))).symm.trans yes
  rw [residue_odds] at score
  apply pass_iff.mpr
  intro j pos le
  by_cases old : j≤66
  · exact pass_iff.mp first _ pos old
  have eq := odd_split 66 (j-66) n
  rw [Nat.sub_add_cancel (by omega : 66≤j)] at eq
  unfold aboveLine odds at *
  omega

private theorem admitted {r i z : ℕ} (hr : seed r) (hi : i ∈ source r)
    (hz : z=1 ∨ z=7) :
    let n := place (child r i) z
    n ∈ RunPair.remaining ∧ n%2^18=r := by
  obtain ⟨lo,up,col,low,addr⟩ := location hr hi hz
  obtain ⟨yes,score⟩ := (mem_filter.mp hi).2
  have pass := extend low yes score
  have mod12 : place (child r i) z%12=7 := by
    unfold seed at hr
    norm_num at addr
    omega
  refine ⟨mem_remaining.mpr ⟨⟨lo,up,mod12,pass_iff.mp pass⟩,single_safe hr addr,?_⟩,addr⟩
  omega


private noncomputable def column (r : ℕ) :=
  RunPair.remaining.filter fun n => n%2^18=r

private theorem two_columns {S R : Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ}
    (map : ∀ i ∈ S, ∀ z, z=1 ∨ z=7 →
      f i z ∈ R ∧ f i z%9=z ∧ f i z%2^66=child r i) : S.card*2 ≤ R.card := by
  let both : Finset ℕ := {1,7}
  have data (a : ℕ × ℕ) (ha : a ∈ S ×ˢ both) :
      f a.1 a.2 ∈ R ∧ f a.1 a.2%9=a.2 ∧ f a.1 a.2%2^66=child r a.1 := by
    obtain ⟨hi,hz⟩ := mem_product.mp ha
    exact map _ hi _ (by simpa only [both,mem_insert,mem_singleton] using hz)
  have size : (S ×ˢ both).card=S.card*2 := by
    rw [card_product,show both.card=2 by unfold both;decide]
  rw [←size]
  apply card_le_card_of_injOn (fun a => f a.1 a.2)
  · intro a ha
    exact (data a ha).1
  · intro a ha b hb eq
    obtain ⟨_,ca,la⟩ := data a ha
    obtain ⟨_,cb,lb⟩ := data b hb
    change f a.1 a.2=f b.1 b.2 at eq
    rw [eq,cb] at ca
    rw [eq,lb] at la
    apply Prod.ext
    · exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel la.symm)
    · exact ca.symm

private theorem column_size {r : ℕ} (hr : seed r) : 5479370662688 ≤ (column r).card := by
  have h : (source r).card * 2 ≤ (column r).card := by
    apply two_columns (r:=r) (f:=fun i z => place (child r i) z)
    intro i hi z hz
    obtain ⟨_,_,col,low,_⟩ := location hr hi hz
    exact ⟨mem_filter.mpr (admitted hr hi hz),col,low⟩
  rwa [source_size hr] at h

private theorem removed_in (s : Finset ℕ) {k : ℕ}
    (ha : k ≤ (s.filter (fun n => n%2^18=183295)).card)
    (hb : k ≤ (s.filter (fun n => n%2^18=236031)).card) :
    k+k ≤ (s.filter paired).card := by
  let a := s.filter (fun n => n%2^18=183295)
  let b := s.filter (fun n => n%2^18=236031)
  have sep : Disjoint a b := by
    apply disjoint_left.mpr
    intro n ha hb
    exact (by decide : (183295:ℕ) ≠ 236031)
      ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have sub : a ∪ b ⊆ s.filter paired := by
    intro n hn
    rcases mem_union.mp hn with x | y
    · exact mem_filter.mpr ⟨(mem_filter.mp x).1,Or.inl (mem_filter.mp x).2⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp y).1,Or.inr (mem_filter.mp y).2⟩
  have bound := card_le_card sub
  rw [card_union_of_disjoint sep] at bound
  exact (Nat.add_le_add ha hb).trans bound

/-- A certified lower bound on the number of distinct former tests
with a proved 30-versus-27 meeting. Further lifts may exist. -/
theorem removed : 10958741325376 ≤ (RunPair.remaining.filter paired).card :=
  removed_in RunPair.remaining (k:=5479370662688) (column_size (r:=183295) (Or.inl rfl))
    (column_size (r:=236031) (Or.inr rfl))

private theorem subtract (S : Finset ℕ) {k : ℕ} (h : k ≤ (S.filter paired).card) :
    (S.filter (fun x => ¬paired x)).card + k ≤ S.card := by
  have e : (S.filter paired).card + (S.filter (fun x => ¬paired x)).card = S.card :=
    card_filter_add_card_filter_not paired
  exact (Nat.add_le_add_left h _).trans_eq ((Nat.add_comm _ _).trans e)

theorem saved : (RunPair.remaining.filter (fun n => ¬paired n)).card + 10958741325376 ≤ RunPair.remaining.card :=
  subtract RunPair.remaining removed

private theorem less (m n : ℕ) (h : m+10958741325376 ≤ n) (top : n≤222903255476944609) :
    m≤222892296735619233 := by omega

theorem new_ceiling : (RunPair.remaining.filter (fun n => ¬paired n)).card ≤ 222892296735619233 :=
  less (RunPair.remaining.filter (fun n => ¬paired n)).card RunPair.remaining.card saved remaining_size

end CollatzMarks.PrefixCut
