import CollatzMarks.RunGate

/-! A least failing unit below the cycle threshold. It need not be
a member of the cycle. The five-step identity is Room A's parent
in ReverseGate.lean. Choosing the minimum over all failing units
lets the same identity remove more cases. -/

namespace CollatzMarks.RunPair
open CollatzMarks.Cycle Finset
open private passes_equal from CollatzMarks.GateCount

/-- Room A's five-step parent. When that parent is prime to three,
minimality alone rules it out, even outside any verified interval. -/
theorem parent (d : ℕ) : (collatzStep^[5]) (8*d+3)=9*d+4 := by
  have steps : collatzStep (8*d+3)=24*d+10 ∧ collatzStep (24*d+10)=12*d+5 ∧
      collatzStep (12*d+5)=36*d+16 ∧ collatzStep (36*d+16)=18*d+8 ∧
      collatzStep (18*d+8)=9*d+4 := by
    simp only [collatzStep,Nat.even_iff]
    split_ifs <;> omega
  obtain ⟨a,b,c,e,f⟩ := steps
  change collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (8*d+3)))))=_
  rw [a,b,c,e,f]


/-- Only this residue modulo 27 can still have a five-step parent
outside the verified range and divisible by three. -/
theorem surviving_parent {n : ℕ} (h : LeastUnitFailure n) (rem : n%9=4) :
    n%27=4 ∧ ∀ F, Floor F → 9*F+5<8*n := by
  let d := n/9
  have eq : n=9*d+4 := by unfold d;omega
  have bad : ¬ReachesOne (8*d+3) := by
    rw [←reachesOne_iterate_iff _ 5,parent,←eq]
    exact h.bad
  have mult : (8*d+3)%3=0 := by
    by_contra un
    exact bad (h.smaller _ (by omega) un)
  refine ⟨by omega,?_⟩
  intro F floor
  have lt : F < 8*d+3 := lt_of_not_ge (fun small => bad (floor _ (by omega) small))
  omega

/-- Addresses left for a least failing unit, conditional on the
71-bit floor. Their *number* is bounded without using that premise. -/
def Eligible (n : ℕ) : Prop :=
  Candidate n ∧ single 68 n=true ∧
  (n%9=1 ∨ n%9=7 ∨ (n%27=4 ∧ 9*2^71+5<8*n))

noncomputable def remaining : Finset ℕ := by
  classical
  exact (range (sweep+1)).filter Eligible

theorem mem_remaining {n : ℕ} : n ∈ remaining ↔ Eligible n := by
  classical
  rw [remaining,mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨mem_range.mpr (Nat.lt_succ_of_le h.1.2.1),h⟩⟩

theorem eligible {n : ℕ} (floor : Floor (2^71)) (h : LeastUnitFailure n)
    (le : n≤sweep) : Eligible n := by
  have high := h.above floor
  have phase : n%12=7 := by
    rcases h.phases with a|a
    · exact a
    · have t := (h.odd_parent (by omega)).2 _ floor
      unfold sweep at le
      omega
  have never (i : ℕ) := high.trans_le (h.high i)
  refine ⟨⟨high,le,phase,fun i hi _ => high_prefix never h.high hi⟩,survives h _,?_⟩
  by_cases rem : n%9=4
  · obtain ⟨res,rate⟩ := surviving_parent h rem
    exact .inr (.inr ⟨res,rate _ floor⟩)
  omega

theorem locate (floor : Floor (2^71)) {n p : ℕ}
    (hn : 2<n) (hp : 0<p) (ret : (shortcut^[p]) n=n) (short : p<217976794617) :
    ∃ x ∈ remaining, LeastUnitFailure x := by
  obtain ⟨t,c,_,loop,_⟩ := locate_minimum floor hn hp ret short
  obtain ⟨lo,hi,res,_⟩ := c
  have bad := never_one (by omega) hp loop
  obtain ⟨x,h⟩ := LeastUnitFailure.of_failure (by omega) bad
  have small := (h.at_most (by omega) bad).trans hi
  exact ⟨x,mem_remaining.mpr (eligible floor h small),h⟩

def Settled (x : ℕ) := ReachesOne x ∨ ∃ y < x, y%3≠0 ∧ Meet x y

/-- Each remaining test admits either direct convergence or an
ordinary-clock meeting with a smaller positive number prime to three. -/
theorem period (floor : Floor (2^71)) (tests : ∀ x ∈ remaining, Settled x) {n p : ℕ}
    (hn : 2<n) (hp : 0<p) (ret : (shortcut^[p]) n=n) : 217976794617 ≤ p := by
  by_contra! short
  obtain ⟨x,mem,h⟩ := locate floor hn hp ret short
  rcases tests _ mem with good|⟨y,small,unit,meet⟩
  · exact h.bad good
  · exact h.no_meeting small unit meet

private theorem earlier {x d i : ℕ} (hi : i≤d) (ok : single d x=true) :
    single i x=true := by
  induction hi with
  | refl => exact ok
  | step _ ih =>
    rw [single,Bool.and_eq_true] at ok
    exact ih ok.1

private theorem strip {S : Finset ℕ} {z d B m : ℕ}
    (co : Nat.Coprime (2^d) m) (dep : d ≤ 68)
    (h : ∀ x ∈ S, Eligible x ∧ x%m=z ∧ B<x ∧ x≤B+2^d*m) :
    S.card ≤ (kept d).card := by
  apply card_le_card_of_injOn (fun x => x%2^d)
  · intro x hx
    obtain ⟨⟨⟨_,_,_,hi⟩,live,_⟩,_⟩ := h x hx
    have eq := Nat.mod_modEq x (2^d)
    have test : passes d x=true := pass_iff.mpr fun i a b => hi i a (b.trans dep)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
      (passes_equal eq).trans test⟩,(single_equal eq).trans (earlier dep live)⟩
  · intro x hx y hy same
    obtain ⟨_,a,lx,ux⟩ := h x hx
    obtain ⟨_,b,ly,uy⟩ := h y hy
    have mod : x ≡ y [MOD 2^d*m] :=
      (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨same,a.trans b.symm⟩
    have low := Nat.ModEq.sub_right lx ly mod
    have := low.eq_of_lt_of_lt (by omega) (by omega)
    omega

private abbrev start1 := 2^71+2^66*9
private abbrev start2 := start1+2^63*9

/-- A column modulo nine fits into three consecutive strips. -/
private theorem column {S : Finset ℕ} {z : ℕ}
    (h : ∀ x ∈ S, Eligible x ∧ x%9=z) :
    S.card ≤ (kept 66).card + ((kept 63).card + (kept 62).card) := by
  let hi := S.filter (fun x => ¬ x≤start1)
  rw [←card_filter_add_card_filter_not (s:=S) (p:=fun x => x≤start1)]
  apply Nat.add_le_add
  · apply strip (z:=z) (m:=9) (B:=2^71) (d:=66) (by decide) (by decide)
    intro x hx
    obtain ⟨mem,le⟩ := mem_filter.mp hx
    obtain ⟨e,r⟩ := h x mem
    exact ⟨e,r,e.1.1,le⟩
  · change hi.card ≤ _
    rw [←card_filter_add_card_filter_not (s:=hi) (p:=fun x => x≤start2)]
    apply Nat.add_le_add
    · apply strip (z:=z) (m:=9) (B:=start1) (d:=63) (by decide) (by decide)
      intro x hx
      obtain ⟨mem,le⟩ := mem_filter.mp hx
      obtain ⟨old,gt⟩ := mem_filter.mp mem
      obtain ⟨e,r⟩ := h x old
      exact ⟨e,r,lt_of_not_ge gt,le⟩
    · apply strip (z:=z) (m:=9) (B:=start2) (d:=62) (by decide) (by decide)
      intro x hx
      obtain ⟨mem,gt⟩ := mem_filter.mp hx
      obtain ⟨e,r⟩ := h x (mem_filter.mp mem).1
      exact ⟨e,r,lt_of_not_ge gt,e.1.2.1.trans (by decide)⟩

private theorem split_card (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    {a b : ℕ} (l : (s.filter p).card ≤ a) (r : (s.filter (fun x => ¬p x)).card ≤ b) :
    s.card ≤ a+b := (card_filter_add_card_filter_not p).symm.le.trans (Nat.add_le_add l r)

/-- The third column only occurs in the upper part of the interval,
and only for a single residue modulo 27. -/
theorem envelope :
    remaining.card ≤
      (kept 66).card + ((kept 63).card + (kept 62).card) +
        ((kept 66).card + ((kept 63).card + (kept 62).card) + (kept 64).card) := by
  let rest := remaining.filter (fun x => ¬ x%9=1)
  apply split_card remaining (fun x => x%9=1)
  · apply column (z:=1)
    intro x hx
    obtain ⟨mem,r⟩ := mem_filter.mp hx
    exact ⟨mem_remaining.mp mem,r⟩
  · apply split_card rest (fun x => x%9=7)
    · apply column (z:=7)
      intro x hx
      obtain ⟨mem,r⟩ := mem_filter.mp hx
      exact ⟨mem_remaining.mp (mem_filter.mp mem).1,r⟩
    · apply strip (d:=64) (z:=4) (m:=27) (B:=9*2^68) (by decide) (by decide)
      intro x hx
      obtain ⟨mem,no7⟩ := mem_filter.mp hx
      obtain ⟨old,no1⟩ := mem_filter.mp mem
      have e := mem_remaining.mp old
      obtain ⟨r,lower⟩ := (e.2.2.resolve_left no1).resolve_left no7
      exact ⟨e,r,by omega,e.1.2.1.trans (by decide)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem strip_counts : (kept 66).card=81535976168087561 ∧
    (kept 63).card=12303155268018275 ∧ (kept 62).card=6151577634009138 ∧
    (kept 64).card=22921837336714661 := by
  simp only [count_kept]
  decide +kernel

theorem remaining_size : remaining.card ≤ 222903255476944609 := by
  have h := envelope
  obtain ⟨a,b,c,d⟩ := strip_counts
  rw [a,b,c,d] at h
  exact h

end CollatzMarks.RunPair
