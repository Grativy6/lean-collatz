import CollatzMarks.NearEdge
import CollatzMarks.Backtrack
import CollatzMarks.Roll.Projection
import CollatzMarks.Ternary.RayPrice
import CollatzMarks.Ternary.Bands

/-! Keep the direction of the implication through the surviving swaps.
Only the originally failing side has a minimum attached to it. -/

namespace CollatzMarks.Front
open Roll RunPair Origin

/-- Ordinary clock t = 2 K + 7 on the original path. -/
def Thirteen (q r : ℕ) : Prop :=
  ∀ d w, Return q d w → 2*r+d=28 →
    ∀ i≤64, 2*w+1 ≤ (shortcut^[i]) (2*w+1)

private theorem near_trace {n q r d w : ℕ} (src : Source q n r) (h : Return q d w)
    (clock : 2*r+d=28) :
    ∃ s l c, Trade.Trace n q r s l c w ∧ Trade.cost r s l=13 := by
  cases h with
  | a a s u w ea eb =>
    exact ⟨_,_,_,Trade.first_trace src rfl ea eb,by unfold Trade.cost;omega⟩
  | b a s u w ea eb =>
    exact ⟨_,_,_,Trade.second_trace src rfl ea eb,by unfold Trade.cost;omega⟩

theorem cutoff {n q r : ℕ} (fail : LeastUnitFailure n) (src : Source q n r) :
    Thirteen q r := by
  intro d w h clock i lim
  obtain ⟨_,_,_,tr,k⟩ := near_trace src h clock
  by_contra! low
  rcases Near.rescue tr h.swap (fail.above CollatzMarks.Cycle.checked_floor) k lim low with
    finish|⟨y,sm,un,met⟩
  · exact fail.bad finish
  · exact fail.no_meeting sm un met

/-- At that clock there are only two cases that still require a test. -/
theorem two_left {q d w r : ℕ} (h : Return q d w) (clock : 2*r+d=28)
    (keep : Rewind.unresolved q r) :
    (r=10 ∧ d=8 ∧ q%64=4 ∧ w=9*(q/64)) ∨
    (r=8 ∧ d=12 ∧ q%256=115 ∧ w=81*(q/256)+36) := by
  obtain ⟨kx,ky,kz⟩ := keep
  cases h with
  | a a s u w ea eb =>
    have e : s=0 := by omega
    subst s
    simp only [pow_zero,one_mul] at ea eb
    omega
  | b a s u w ea eb =>
    have e : s≤1 := by omega
    interval_cases s <;> norm_num at ea eb <;> omega

/-- Once the entry conditions hold these two direct computations
cover every potential cost-thirteen swap. -/
def stays (p : ℕ) := ∀ i : Fin 65, p ≤ (shortcut^[i.val]) p

def test (q r : ℕ) :=
  (r=10 ∧ q%64=4 → stays (18*(q/64)+1)) ∧
  (r=8 ∧ q%256=115 → stays (162*(q/256)+73))

theorem test_iff {q r : ℕ} (keep : Rewind.unresolved q r) :
    test q r ↔ Thirteen q r := by
  constructor
  · rintro ⟨a,b⟩ d w h k i le
    rcases two_left h k keep with ⟨rfl,_,res,rfl⟩|⟨rfl,_,res,rfl⟩
    · rw [show 2*(9*(q/64))+1=18*(q/64)+1 by omega]
      exact a ⟨rfl,res⟩ ⟨i,by omega⟩
    · rw [show 2*(81*(q/256)+36)+1=162*(q/256)+73 by omega]
      exact b ⟨rfl,res⟩ ⟨i,by omega⟩
  · intro ok
    constructor
    · rintro ⟨rfl,rem⟩ i
      let z := q/64
      have h : Return q 8 (9*z) := by
        rw [show q=16*(4*z)+4 by unfold z;omega]
        exact Return.a _ 0 (108*z+9) _ (by ring) (by ring)
      rw [show 18*(q/64)+1=2*(9*z)+1 by unfold z;omega]
      exact ok _ _ h (by decide) i.val (by omega)
    · rintro ⟨rfl,rem⟩ i
      let z := q/256
      have h : Return q 12 (81*z+36) := by
        rw [show q=32*(8*z+3)+19 by unfold z;omega]
        exact Return.b _ 1 (324*z+147) _ (by ring) (by ring)
      rw [show 162*(q/256)+73=2*(81*z+36)+1 by unfold z;omega]
      exact ok _ _ h (by decide) i.val (by omega)

/-- All admissions are about the same initial parameter and its
decoded start. No 71-bit interval enters this test. -/
def retained (d q : ℕ) : Prop :=
  TernaryPrice.Ray.retain d q ∧
  Rewind.unresolved q (Exit.excess q) ∧
  test q (Exit.excess q) ∧ ¬ LateSwap.Scheduled q

theorem necessary {n q : ℕ} (fail : LeastUnitFailure n)
    (same : Exit.start q=n) (ok : ∀ d, Exit.Pass d q)
    (yes : ReachesOne (right q)) (no : ¬ReachesOne (left q)) :
    ∀ d, retained d q := by
  have dec := Exit.read_source (ok 0)
  rw [same] at dec
  have src := (exact_source _ _ _).mp dec
  have keep := Rewind.necessary fail src
  intro d
  exact ⟨⟨ok d,by rw [same]; exact TernaryPrice.no_extra fail⟩,keep,
    (test_iff keep).mpr (cutoff fail src),fun h => no ((LateSwap.cleared h).reachesOne_iff.mpr yes)⟩

theorem obstruction (bad : ¬CollatzTarget) :
    ∃ q, (∀ d, retained d q) ∧ ReachesOne (right q) ∧ ¬ReachesOne (left q) := by
  obtain ⟨n,fail⟩ : ∃ n, LeastUnitFailure n := by
    by_contra! all
    exact bad (LeastUnitFailure.iff_none.mpr all)
  obtain ⟨q,same,ok,yes,no⟩ := Exit.obstruction fail
  exact ⟨q,necessary fail same ok yes no,yes,no⟩

theorem fixed : CollatzTarget ↔ ∀ q, ∃ d, ¬retained d q := by
  constructor
  · intro yes q
    obtain ⟨d,no⟩ := Exit.fixed.mp yes q
    exact ⟨d,fun ok => no ok.1.1⟩
  · intro exits
    by_contra bad
    obtain ⟨q,live,_⟩ := obstruction bad
    obtain ⟨d,no⟩ := exits q
    exact no (live d)

theorem transfer (depth : ℕ → ℕ) :
    CollatzTarget ↔ ∀ q, retained (depth q) q → ReachesOne (right q) → ReachesOne (left q) := by
  constructor
  · intro yes q _ _
    exact yes _ (by unfold left;omega)
  · intro check
    by_contra bad
    obtain ⟨q,live,yes,no⟩ := obstruction bad
    exact no (check q (live _) yes)

/-- A landing with w divisible by 27 is only possible when
the sender is one modulo three. This cannot happen here. -/
theorem narrow {q w d : ℕ} (edge : Return q d w) (ok : q%3≠1) :
    w%27=6 ∨ w%27=9 ∨ w%27=17 ∨ w%27=18 ∨ w%27=24 := by
  have cases := landing_mod edge.landing
  suffices w%27≠0 by omega
  intro zero
  cases edge with
  | a a s u w first last =>
    have divisor : 9 ∣ u := by
      apply ((by decide : Nat.Coprime 9 2).pow_right s).dvd_of_dvd_mul_left
      rw [←first]
      omega
    cases s with
    | zero => norm_num at first last;omega
    | succ s =>
      have div : 27 ∣ 12*w+9 := by
        rw [←last,pow_succ',mul_assoc]
        have e : 9 ∣ 3^s*u := dvd_mul_of_dvd_right divisor _
        exact Nat.mul_dvd_mul (dvd_refl 3) e
      omega
  | b a s u w first last =>
    have divisor : 3 ∣ u := by
      apply ((by decide : Nat.Coprime 3 2).pow_right s).dvd_of_dvd_mul_left
      rw [←first]
      omega
    rcases s with _|_|s
    · norm_num at first last;omega
    · norm_num at first last;omega
    · have div : 27 ∣ 12*w+9 := by
        rw [←last,show s+1+1=2+s by omega,pow_add,mul_assoc]
        have e : 3 ∣ 3^s*u := dvd_mul_of_dvd_right divisor _
        exact Nat.mul_dvd_mul (show 9 ∣ 3^2 by decide) e
      omega

def Lane (q : ℕ) := q%27=6 ∨ q%27=9 ∨ q%27=17 ∨ q%27=18 ∨ q%27=24

theorem end_lane {q z k t : ℕ} (path : Chain q (k+1) t z) (ok : PairGate.active q) : Lane z := by
  obtain ⟨x,_,_,part,edge,_⟩ := path.last
  apply narrow edge
  cases k with
  | zero =>
    cases part
    have := ok.1
    unfold PairGate.keep at this
    omega
  | succ k =>
    have := landing_mod part.landed
    omega

/-- The orientation changes with every trade. -/
def direction (k w : ℕ) :=
  if k%2=0 then ReachesOne (right w) → ReachesOne (left w)
  else ReachesOne (left w) → ReachesOne (right w)

theorem pull {q z k t : ℕ} (h : Chain q k t z) (prior : ℕ) :
    direction (prior+k) z ↔ direction prior q := by
  induction h generalizing prior with
  | stay => simp
  | @cons q v w d k u edge trail ih =>
    rw [show prior+(k+1)=(prior+1)+k by omega,ih]
    obtain ⟨a,b⟩ := edge.swap
    unfold atLeft at a
    unfold atRight at b
    have l : ReachesOne (right v) ↔ ReachesOne (left q) := by
      rw [←a,reachesOne_iterate_iff]
    have r : ReachesOne (left v) ↔ ReachesOne (right q) := by
      rw [←b,reachesOne_iterate_iff]
    unfold direction
    simp only [l,r]
    split_ifs <;> first | rfl | omega

/-- The terminal question is addressed by (w,k). For a given depth
policy, the surviving sender and its elapsed time are unique. -/
def Ticket (depth : ℕ → ℕ) (k w : ℕ) :=
  Outside w ∧ (0<k → Lane w) ∧ ∃ q t, retained (depth q) q ∧ Chain q k t w

theorem one_origin {depth : ℕ → ℕ} {k w q p t d : ℕ}
    (a : retained (depth q) q) (b : retained (depth p) p)
    (one : Chain q k t w) (two : Chain p k d w) : q=p ∧ t=d :=
  one.screened two a.1.1.1 b.1.1.1

theorem terminal (depth : ℕ → ℕ) :
    CollatzTarget ↔ ∀ k w, Ticket depth k w → direction k w := by
  constructor
  · intro yes k w _
    unfold direction
    split <;> intro _
    · exact yes _ (by unfold left;omega)
    · exact yes _ (by unfold right;omega)
  · intro solve
    apply (transfer depth).mpr
    intro q fee yes
    by_contra no
    obtain ⟨t,hit⟩ := yes
    have gap : SplitAt q t := Or.inl ⟨hit,no⟩
    obtain ⟨k,d,w,chain,out,_⟩ := escape gap
    have filter : 0<k → Lane w := by
      intro pos
      cases k with
      | zero => omega
      | succ k => exact end_lane chain fee.1.1.1
    have goal := solve k w ⟨out,filter,q,d,fee,chain⟩
    have first : direction 0 q := (pull chain 0).mp (by simpa using goal)
    exact no (first ⟨t,hit⟩)

end CollatzMarks.Front
