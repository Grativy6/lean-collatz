import CollatzMarks.RisingPrice
import CollatzMarks.IntervalCertificate

/-! A finite count on the quotient inside any one of the original addresses.
The mechanism is classical parity counting. Here a low count supplies a
meeting with a strictly smaller checkpoint or an actual hit of one. -/

namespace CollatzMarks.Thin

open Finset
open private finds_two_mod_three from CollatzMarks.Ancestry
open private profile_shift profile_end count_le from CollatzMarks.Window
open private odd_split to_short from CollatzMarks.RisingPrice

def Resolved (n : ℕ) : Prop := ReachesOne n ∨ ∃ p < n, p%12=5 ∧ Meet n p

def odds (j n : ℕ) := (shortcutProfile j n).1

private theorem odds_next (j n : ℕ) :
    odds (j+1) n = odds j n + oddUpdate ((shortcut^[j]) n) := by
  induction j generalizing n with
  | zero => simp [odds,shortcutProfile]
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    change odds (j+1) (shortcut n)+oddUpdate n =
      (odds j (shortcut n)+oddUpdate n)+_
    rw [ih]
    omega

private theorem reachable (x t : ℕ) : Visits x ((shortcut^[t]) x) := by
  have h := ordinary_profile t 0 x
  refine ⟨t+(shortcutProfile t x).1,?_⟩
  simpa only [Nat.mul_zero,Nat.zero_add,profile_end] using h

/-- A small state can be converted into a checkpoint companion without
assuming convergence below the starting value. -/
private theorem floor_bound {n x : ℕ} (bad : ¬Resolved n)
    (hx : 0<x) (hits : Visits n x) : n+1 ≤ 16*(x+1) := by
  obtain ⟨i,hi⟩ := hits
  obtain done | ⟨j,z,hj,ho,ht,hb⟩ := finds_two_mod_three x hx
  · obtain ⟨t,e⟩ := done
    exact False.elim (bad (.inl ⟨t+i,by rw [Function.iterate_add_apply,hi,e]⟩))
  obtain ⟨p,s,h5,he,size⟩ := bounded_ancestor_of_two_mod_three ho ht
  by_contra! small
  exact bad (.inr ⟨p,by omega,h5,j+i,s,by rw [Function.iterate_add_apply,hi,hj,he]⟩)

private theorem safe_height {n : ℕ} (hn : 0<n) (bad : ¬Resolved n) (i : ℕ) :
    n+1 ≤ 16*((shortcut^[i]) n+1) ∧ 256 ≤ (shortcut^[i]) n+1 := by
  have high : 4478976 < n := by
    by_contra! small
    exact bad (.inl (reaches_one_through_period n hn small))
  have pos : 0 < (shortcut^[i]) n := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      rw [Function.iterate_succ_apply',shortcut]
      split <;> omega
  have h := floor_bound bad pos (reachable n i)
  exact ⟨h,by omega⟩

private theorem single {x : ℕ} (hx : 256 ≤ x+1) :
    512*(shortcut x+1) ≤ 257*3^(oddUpdate x)*(x+1) := by
  by_cases e : x%2=0 <;> simp [shortcut,oddUpdate,e] <;> omega

private theorem growth_bound {n : ℕ} (hn : 0<n) (bad : ¬Resolved n) (j : ℕ) :
    512^j * ((shortcut^[j]) n+1) ≤ 257^j * 3^(odds j n) * (n+1) := by
  induction j with
  | zero => simp [odds,shortcutProfile]
  | succ j ih =>
    let x := (shortcut^[j]) n
    have h := single (safe_height hn bad j).2
    rw [Function.iterate_succ_apply',odds_next,pow_succ,pow_succ,pow_add]
    calc
      _ = 512^j*(512*(shortcut x+1)) := by ring
      _ ≤ 512^j*(257*3^(oddUpdate x)*(x+1)) := Nat.mul_le_mul_left _ h
      _ = 257*3^(oddUpdate x)*(512^j*(x+1)) := by ring
      _ ≤ 257*3^(oddUpdate x)*(257^j*3^(odds j n)*(n+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by dsimp [x];ring

/-- The integer comparison behind the eight-step block. -/
private theorem ratio (r : ℕ) :
    16*257^(11+8*r)*3^(5*r+4) < 512^(11+8*r) := by
  calc
    _ = (16*257^11*3^4)*(257^8*3^5)^r := by rw [pow_add,pow_add,pow_mul,pow_mul,mul_pow];ring
    _ < 512^11*(512^8)^r := Nat.mul_lt_mul_of_lt_of_le
      (by decide) (Nat.pow_le_pow_left (by decide) _) (Nat.pow_pos (by decide))
    _ = _ := by rw [pow_add,pow_mul]

/-- Fewer than 5r+5 odd updates force a real handoff in ordinary time. -/
theorem resolves_of_low {n r : ℕ} (hn : 0<n) (low : odds (11+8*r) n < 5*r+5) :
    Resolved n := by
  by_contra bad
  let t := 11+8*r
  have bound := growth_bound hn bad t
  have floor := (safe_height hn bad t).1
  have hz : 512^t*(n+1) ≤ 16*257^t*3^(5*r+4)*(n+1) := calc
    _ ≤ 512^t*(16*((shortcut^[t]) n+1)) := Nat.mul_le_mul_left _ floor
    _ = 16*(512^t*((shortcut^[t]) n+1)) := by ring
    _ ≤ 16*(257^t*3^(odds t n)*(n+1)) := Nat.mul_le_mul_left _ bound
    _ = 16*257^t*3^(odds t n)*(n+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (show odds t n ≤ 5*r+4 by dsimp [t];omega)))
  exact (not_lt_of_ge (Nat.le_of_mul_le_mul_right hz (Nat.succ_pos n))) (ratio r)

def start (a k : ℕ) := a+4478976*k

def score (a d k : ℕ) := odds (11+d) (start a k)

private theorem shifted (a d k v : ℕ) :
    shortcutProfile (11+d) (start a (k+2^d*v)) =
      (score a d k,3^(score a d k)*(2187*v)+(shortcut^[11+d]) (start a k)) := by
  rw [show start a (k+2^d*v) = 2^(11+d)*(2187*v)+start a k by
    unfold start; rw [pow_add];ring,profile_shift,profile_end]
  rfl

/-- A finite quotient address controls every one of its lifts. -/
theorem score_period (a d k : ℕ) : score a d (k%2^d) = score a d k := by
  have h := shifted a d (k%2^d) (k/2^d)
  rw [Nat.mod_add_div] at h
  exact (congrArg (fun u : ℕ × ℕ => u.1) h).symm

/-- Each binary split increases the odd count by one on precisely one
child. This is an identity for the pair, without a probability hypothesis. -/
theorem split (a d k : ℕ) :
    let u := score a d k
    (score a (d+1) k=u ∧ score a (d+1) (2^d+k)=u+1) ∨
      (score a (d+1) k=u+1 ∧ score a (d+1) (2^d+k)=u) := by
  have eq := shifted a d k 1
  rw [Nat.mul_one,Nat.add_comm k] at eq
  have cost : odds (11+d) (start a (2^d+k))=score a d k := by unfold odds;rw [eq]
  have move : (shortcut^[11+d]) (start a (2^d+k)) =
      3^(score a d k)*(2187*1)+(shortcut^[11+d]) (start a k) := by
    rw [← profile_end (11+d) (start a (2^d+k)),eq]
  have odd : 3^(score a d k)%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  dsimp only [score]
  rw [←Nat.add_assoc 11 d 1,odds_next,odds_next (11+d) (start a (2^d+k)),cost,move]
  change _ + _ = score a d k ∧ _ ∨ _ + _ = score a d k + 1 ∧ _
  unfold oddUpdate
  split_ifs <;> dsimp [score] at * <;> omega

/-- Number of quotient residues whose last score has not forced a
handoff. Eligibility says nothing about what happens later. -/
def remaining (a r : ℕ) :=
  (Finset.range (2^(8*r))).filter fun k => 5*r+5 ≤ score a (8*r) k

theorem outside_resolves {a r k : ℕ} (hn : 0 < start a k)
    (out : k % 2^(8*r) ∉ remaining a r) : Resolved (start a k) := by
  apply resolves_of_low (r:=r) hn
  change score a (8*r) k < 5*r+5
  rw [← score_period]
  by_contra! h
  exact out (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),h⟩)

theorem score_mass (a d : ℕ) :
    ∑ k ∈ Finset.range (2^d), 2^score a d k = 3^d*2^odds 11 a := by
  induction d with
  | zero => simp [score,start]
  | succ d ih =>
    rw [pow_succ 2 d,Nat.mul_two,Finset.sum_range_add,← Finset.sum_add_distrib,
      pow_succ' 3 d,Nat.mul_assoc,← ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rcases split a d k with ⟨left,right⟩|⟨left,right⟩ <;> rw [left,right,pow_succ] <;> omega

theorem mass_bound (a r : ℕ) :
    2^(5*r+5)*(remaining a r).card ≤ 3^(8*r)*2^odds 11 a := by
  rw [← score_mass,remaining, Finset.card_filter,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  split
  · next h => rw [Nat.mul_one]; exact Nat.pow_le_pow_right (by decide) h
  · simp

/-- Spending 32 further binary digits at a time at least halves the
upper bound. The leading six blocks pay for all eleven fixed bits. -/
def blocks (b : ℕ) := 4*(b+6)

theorem fraction (a b : ℕ) :
    2^b*(remaining a (blocks b)).card < 2^(8*blocks b) := by
  let r := blocks b
  have scale : 2^b*(3^(8*r)*2^11) < 2^(5*r+5)*2^(8*r) := by
    calc
      _ = 2^5*(2*3^32)^(b+6) := by
        rw [show 8*r=32*(b+6) by dsimp [r,blocks];omega,pow_mul 3,mul_pow,pow_add 2 b]
        ring
      _ < 2^5*(2^52)^(b+6) :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide) (by omega)) (by decide)
      _ = _ := by
        rw [← pow_mul,← pow_add,← pow_add]
        congr 1
        unfold r blocks
        omega
  have cap : odds 11 a ≤ 11 := count_le 11 a
  have test : 2^(5*r+5)*(2^b*(remaining a r).card) < 2^(5*r+5)*2^(8*r) := calc
    _ = 2^b*(2^(5*r+5)*(remaining a r).card) := by ring
    _ ≤ 2^b*(3^(8*r)*2^odds 11 a) := Nat.mul_le_mul_left _ (mass_bound a r)
    _ ≤ 2^b*(3^(8*r)*2^11) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) cap))
    _ < _ := scale
  exact Nat.lt_of_mul_lt_mul_left test

/-- There is always a child taking the odd extension. -/
theorem rising_child (a d : ℕ) :
    ∃ k < 2^d, score a d k = odds 11 a + d := by
  induction d with
  | zero => exact ⟨0,by decide,by simp [score,start]⟩
  | succ d ih =>
    obtain ⟨k,small,high⟩ := ih
    rw [pow_succ]
    rcases split a d k with ⟨_,up⟩ | ⟨up,_⟩
    · exact ⟨2^d+k,by omega,by rw [up,high];omega⟩
    · exact ⟨k,by omega,by rw [up,high];omega⟩

theorem nonempty (a b : ℕ) : (remaining a (blocks b)).Nonempty := by
  obtain ⟨k,hk,eq⟩ := rising_child a (8*blocks b)
  exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,by rw [eq]; unfold blocks;omega⟩⟩

/-- An address that the count leaves open can still have a direct
ancestor. This holds on infinitely many lifts of every index. -/
theorem direct_lifts (k r : ℕ) :
    ∃ c h, ∀ t : ℕ, let q := k+2^(8*r)*(c+3^h*t)
      q%2^(8*r)=k%2^(8*r) ∧ Reverse.HasAncestor (Reverse.home q) := by
  obtain ⟨c,h,all⟩ := Reverse.inside_every_progression k (Nat.two_pow_pos (8*r))
  exact ⟨c,h,fun t => ⟨Nat.add_mul_mod_self_left _ _ _,all t⟩⟩
/-- Counting by the number of new odd moves takes d+1 terms, even
when the original quotient period has size 2^d. -/
theorem binomial_reading (a d : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range (2^d), f (score a d k) =
      ∑ j ∈ Finset.range (d+1), d.choose j * f (odds 11 a+j) := by
  induction d generalizing f with
  | zero => simp [score,start]
  | succ d ih =>
    let u := odds 11 a
    have last : (∑ j ∈ Finset.range (d+1), d.choose (j+1) * f (u+(j+1))) + f u =
        ∑ j ∈ Finset.range (d+1), d.choose j * f (u+j) := by
      rw [Finset.sum_range_succ (n:=d) (f:=fun j => d.choose (j+1) * f (u+(j+1))),
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d),zero_mul,add_zero]
      conv_rhs => rw [Finset.sum_range_succ']
      simp
    calc
      _ = ∑ k ∈ Finset.range (2^d), (f (score a d k) + f (score a d k+1)) := by
        rw [pow_succ 2 d,Nat.mul_two,Finset.sum_range_add,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rcases split a d k with ⟨l,r⟩ | ⟨l,r⟩
        · rw [l,r]
        · rw [l,r,Nat.add_comm]
      _ = ∑ j ∈ Finset.range (d+1), d.choose j * (f (u+j)+f (u+j+1)) :=
        ih (fun x => f x+f (x+1))
      _ = _ := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [u,Nat.choose_succ_succ,add_mul,mul_add,Finset.sum_add_distrib,
          Nat.choose_zero_right,one_mul,Nat.add_zero,←Nat.add_assoc]
        simp only [Nat.succ_eq_add_one]
        simp only [u,←Nat.add_assoc] at last
        omega

/-- The number excluded by this single test is the period minus this
upper tail. The formula is exact even when other evidence resolves more. -/
theorem remaining_exact (a r : ℕ) :
    (remaining a r).card =
      ∑ j ∈ Finset.range (8*r+1),
        if 5*r+5 ≤ odds 11 a + j then (8*r).choose j else 0 := by
  rw [remaining,Finset.card_filter]
  have h := binomial_reading a (8*r) (fun x => if 5*r+5 ≤ x then 1 else 0)
  simpa only [mul_ite,mul_one,mul_zero] using h


private theorem earlier {d D : ℕ} (hd : d≤D) (a k : ℕ)
    (full : score a D k = odds 11 a + D) : d ≤ score a d k := by
  have h := odd_split (11+d) (D-d) (start a k)
  rw [show D-d+(11+d)=11+D by omega] at h
  have cap := count_le (D-d) ((shortcut^[11+d]) (start a k))
  unfold score odds at *
  omega

/-- A single genuine start can survive all the tests through any
prescribed finite round. Its component can be chosen independently. -/
theorem finite_survival {target : ℕ} (pos : 0<target) (a H B : ℕ) :
    ∃ k ≥ B, Meet (start a k) target ∧
      ∀ b ≤ H, k % 2^(8*blocks b) ∈ remaining a (blocks b) := by
  let D := 8*blocks H
  obtain ⟨c,_,hc⟩ := rising_child a D
  obtain ⟨v,hv,_,meet⟩ := Progression.meets_every_address pos (11+D) 7 (start a c) B
  let k := c+2^D*v
  have eq : start a k=start a c+2^(11+D)*3^7*v := by
    dsimp [start,k];rw [pow_add];ring
  have high : score a D k=odds 11 a+D := by
    unfold score odds
    unfold k
    rw [shifted]
    exact hc
  have ge : B≤k :=
    hv.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos D)).trans (Nat.le_add_left _ _))
  refine ⟨k,ge,eq.symm ▸ meet,?_⟩
  intro b hb
  have early := earlier (show 8*blocks b ≤ D by dsimp [D,blocks];omega) a k high
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
  rw [score_period]
  unfold blocks at *
  omega

private theorem loop_count (j : ℕ) : 2*odds j 1 ≤ j+1 ∧ 2*odds j 2 ≤ j := by
  induction j with
  | zero => simp [odds,shortcutProfile]
  | succ j ih =>
    have ha : odds (j+1) 1=odds j 2+1 := by
      change (shortcutProfile j (shortcut 1)).1 + oddUpdate 1 = _
      rw [show shortcut 1=2 by decide,show oddUpdate 1=1 by decide]
      rfl
    have hb : odds (j+1) 2=odds j 1 := by
      change (shortcutProfile j (shortcut 2)).1 + oddUpdate 2 = _
      rw [show shortcut 2=1 by decide,show oddUpdate 2=0 by decide,Nat.add_zero]
      rfl
    omega

/-- The ordinary loop forces permanent exit from the late rounds. -/
theorem eventual_exit {a k : ℕ} (done : ReachesOne (start a k)) :
    ∃ B, ∀ b ≥ B, k % 2^(8*blocks b) ∉ remaining a (blocks b) := by
  obtain ⟨j,hj⟩ := done
  obtain ⟨d,hit,_⟩ := to_short (by decide : 1%2=1) hj
  refine ⟨d,?_⟩
  intro b hb h
  let r := blocks b
  let m := 11+8*r-d
  have whole : m+d=11+8*r := by dsimp [m,r,blocks];omega
  have cap := count_le d (start a k)
  have count := odd_split d m (start a k)
  rw [whole,hit] at count
  have lower := (Finset.mem_filter.mp h).2
  rw [score_period] at lower
  have half := (loop_count m).1
  change 5*r+5 ≤ odds (11+8*r) (start a k) at lower
  unfold odds at lower half
  dsimp [m,r,blocks] at *
  omega

/-- The remaining quantifier concerns each fixed natural index. Here
the parent grid is exactly the one used in the 44,074-address reduction. -/
theorem collatz_iff_exit : CollatzTarget ↔
    ∀ a < 4478976, ∀ k, Refined.Candidate (start a k) →
      ∃ b, k % 2^(8*blocks b) ∉ remaining a (blocks b) := by
  constructor
  · intro all a _ k clear
    have ht : TernaryCandidate (start a k%2187) :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp clear.2).1
    have mark := ((ternary_period _).mp ht).1
    obtain ⟨B,hB⟩ := eventual_exit (a:=a) (k:=k) (all _ (by omega))
    exact ⟨B,hB B le_rfl⟩
  · intro h
    apply Refined.collatz_iff_refined_meetings.mpr
    intro n c
    let a := n%4478976
    let k := n/4478976
    have ht : TernaryCandidate (n%2187) :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp c.2).1
    have mark := ((ternary_period _).mp ht).1
    have e : start a k=n := Nat.mod_add_div _ _
    obtain ⟨b,hb⟩ := h a (Nat.mod_lt _ (by decide)) k (e.symm ▸ c)
    exact e ▸ (outside_resolves (a:=a) (r:=blocks b) (by omega) hb)

theorem surviving_then_leaving (H B : ℕ) :
    ∃ k ≥ B, Refined.Candidate (Reverse.home k) ∧ ReachesOne (Reverse.home k) ∧
      (∀ b ≤ H, k % 2^(8*blocks b) ∈ remaining 236201 (blocks b)) ∧
      ∃ bound > H, ∀ b ≥ bound, k % 2^(8*blocks b) ∉ remaining 236201 (blocks b) := by
  obtain ⟨k,hk,meet,all⟩ := finite_survival (target:=1) (by decide) 236201 H B
  have done := meet.reachesOne_iff.mpr ⟨0,rfl⟩
  obtain ⟨d,hd⟩ := eventual_exit done
  have addr : Reverse.home k%4478976=236201 := by rw [Reverse.home,Nat.add_mul_mod_self_left]
  exact ⟨k,hk,Refined.candidate_at_236201 addr,done,all,
    d+H+1,by omega,fun b hb => hd b (by omega)⟩


/-! ## The original grid after 352 additional binary digits -/

private def cap (k : ℕ) :=
  ∑ j ∈ Finset.range 353, if k≤j then Nat.choose 352 j else 0

private theorem cap_step (k : ℕ) (hk : k≤352) :
    cap k = Nat.choose 352 k + cap (k+1) := by
  have f : Nat.choose 352 k =
      ∑ j ∈ Finset.range 353, if j=k then Nat.choose 352 k else 0 := by
    rw [Finset.sum_ite_eq' (Finset.range 353) k (fun _ => Nat.choose 352 k),
      if_pos (Finset.mem_range.mpr (by omega))]
  unfold cap
  rw [f,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases same : j=k
  · subst j; simp
  · split_ifs <;> omega

/-- The consecutive terms above 215 fall by a factor at most two thirds. -/
private theorem cap_bound (t k : ℕ) (start : 215≤k) (room : 353≤k+t) :
    cap k ≤ 3*Nat.choose 352 k := by
  by_cases large : 352<k
  · have h : cap k = 0 := Finset.sum_eq_zero (by
      intro j hj
      have := Finset.mem_range.mp hj
      exact if_neg (by omega))
    rw [h]
    exact Nat.zero_le _
  cases t with
  | zero => omega
  | succ d =>
    have ih := cap_bound d (k+1) (by omega) (by omega)
    have rate : 3*Nat.choose 352 (k+1) ≤ 2*Nat.choose 352 k := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      rw [Nat.mul_assoc,Nat.choose_succ_right_eq]
      calc
        _ = Nat.choose 352 k * (3*(352-k)) := by ring
        _ ≤ Nat.choose 352 k * (2*(k+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by rw [Nat.succ_eq_add_one];ring
    rw [cap_step k (by omega)]
    omega
termination_by t

private theorem starting_score (a : ℕ) (candidate : DyadicCandidate a) : odds 11 a ≤ 10 := by
  have h4 : a%4=1 := by
    unfold DyadicCandidate at candidate
    omega
  have e : a%2≠0 := by omega
  have half : shortcut a%2=0 := by simp [shortcut,e]; omega
  have start : (shortcutProfile 2 a).1=1 := by simp [shortcutProfile,oddUpdate,half,e]
  have total := odd_split 2 9 a
  have max9 := count_le 9 ((shortcut^[2]) a)
  change (shortcutProfile (9+2) a).1 ≤ 10
  omega

theorem cap_all (a : ℕ) (candidate : DyadicCandidate a) :
    (remaining a 44).card ≤ 3*Nat.choose 352 215 := by
  have small := starting_score a candidate
  refine le_trans ?_ (cap_bound 138 215 le_rfl le_rfl)
  rw [remaining_exact,cap,show 8*44=352 by decide]
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> omega

/-- A binary row has the same number of eligible descendants for each
of its admitted ternary columns. This is a count, not an identification
of the individual indices in those columns. -/
theorem row_size (a r : ℕ) :
    (remaining a r).card = (remaining (a%2048) r).card := by
  have h : a=2^11*(a/2048)+a%2048 := by omega
  have eq : odds 11 a=odds 11 (a%2048) := by
    unfold odds
    conv_lhs => rw [h,profile_shift]
  rw [remaining_exact,remaining_exact,eq]

def children (r : ℕ) :=
  (((List.range 2048).filter (fun d => decide (DyadicCandidate d))).map
    (fun d => Route.columnCount (Refined.row d) * (remaining d r).card)).sum

private theorem row_sums (ds : List ℕ) (hd : ∀ d ∈ ds, DyadicCandidate d) :
    ((ds.map Refined.row).map Route.columnCount).sum ≤
      (ds.map (fun d => Route.columnCount (Refined.row d)*(remaining d 44).card)).sum ∧
    (ds.map (fun d => Route.columnCount (Refined.row d)*(remaining d 44).card)).sum ≤
      ((ds.map Refined.row).map Route.columnCount).sum * (3*Nat.choose 352 215) := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    obtain ⟨ha,rest⟩ := List.forall_mem_cons.mp hd
    obtain ⟨lo,hi⟩ := ih rest
    have good : 0 < (remaining a 44).card := Finset.card_pos.mpr (nonempty a 5)
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    exact ⟨Nat.add_le_add (Nat.le_mul_of_pos_right _ good) lo,
      Nat.add_le_add (Nat.mul_le_mul_left _ (cap_all a ha)) hi⟩

set_option maxRecDepth 4096 in
private theorem binomial_check : 44074*(3*Nat.choose 352 215) < 2^352 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 215≤352)]
  decide +kernel

/-- On the refined grid all the retained children together occupy less
than one parent's share. Every eligible parent still has at least one. -/
theorem below_one_parent : 44074 ≤ children 44 ∧ children 44 < 2^352 := by
  let ds := (List.range 2048).filter (fun d => decide (DyadicCandidate d))
  have rows := row_sums ds (by
    intro d h
    exact of_decide_eq_true (List.mem_filter.mp h).2)
  change Route.countGrid Refined.row ≤ children 44 ∧
    children 44 ≤ Route.countGrid Refined.row * (3*Nat.choose 352 215) at rows
  rw [Refined.remaining_addresses] at rows
  exact ⟨rows.1,rows.2.trans_lt binomial_check⟩

end CollatzMarks.Thin
