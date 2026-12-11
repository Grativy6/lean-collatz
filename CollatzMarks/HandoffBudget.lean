import CollatzMarks.Handoff
import CollatzMarks.Frontier
import CollatzMarks.IntervalCertificate

/-! A previously certified interval supplies a uniform multiplicative bound
on every odd step that has yet to visit it. -/
namespace CollatzMarks.Handoff

/-- Either the marked prefix visits a positive value below `b`, or its
product of odd-step factors is bounded using the same `b` throughout. -/
theorem floor_or_product {u y : ℕ} {w : List ℕ} (h : History 3 u w y) (b : ℕ) :
    (∃ t ≤ w.length+w.sum, 0 < (collatzStep^[t]) u ∧ (collatzStep^[t]) u < b) ∨
    b^w.length * 2^w.sum * y ≤ (3*b+1)^w.length * u := by
  induction h with
  | nil ho => exact Or.inr (by simp)
  | @cons n m z k w hn hk he tail ih =>
    by_cases low : n < b
    · exact Or.inl ⟨0,Nat.zero_le _,by change 0<n; omega,low⟩
    have first : (collatzStep^[k+1]) n = m :=
      by simpa [Nat.add_comm] using (show History 3 n [k] m from .cons hn hk he (.nil tail.start_odd)).ordinary
    obtain ⟨t,ht,hpos,hlt⟩ | hs := ih
    · refine Or.inl ⟨t+(k+1),by simp only [List.length_cons,List.sum_cons]; omega,?_⟩
      rw [Function.iterate_add_apply,first]
      exact ⟨hpos,hlt⟩
    · right
      have one : b*(2^k*m) ≤ (3*b+1)*n := by
        rw [← he, show b*(3*n+1) = 3*(b*n)+b by ring, show (3*b+1)*n = 3*(b*n)+n by ring]; omega
      calc
        _ = b*2^k*(b^w.length*2^w.sum*z) := by simp only [List.length_cons,List.sum_cons,pow_succ,pow_add]; ring
        _ ≤ b*2^k*((3*b+1)^w.length*m) := Nat.mul_le_mul_left _ hs
        _ = (3*b+1)^w.length*(b*(2^k*m)) := by ring
        _ ≤ (3*b+1)^w.length*((3*b+1)*n) := Nat.mul_le_mul_left _ one
        _ = _ := by simp only [List.length_cons,pow_succ]; ring

/-- This number is one higher than the proved finite interval. Outside the
interval we may use it as the lower bound in every odd-step factor. -/
def protectedFloor : ℕ := 4478977

/-- A test based on the number of odd updates, the halving marks and the
return phase. The strict inequality also handles small multiplicative margins. -/
def budget (a : ℕ) (w : List ℕ) (e : ℕ) : Prop :=
  2^e * (3*protectedFloor+1)^w.length < protectedFloor^w.length * 2^(w.sum+a)

/-- For a prefix exceeding the required halving budget, an actual visit
to the protected interval or a smaller seventeen-index companion is assured. -/
theorem discharge_of_budget {q a u y e : ℕ} {w : List ℕ} (hx : 4+81*q=2^a*u)
    (h : History 3 u w y) (hp : alignmentPhase y=some e) (cost : budget a w e) :
    (∃ j ≤ w.length+w.sum+a+3, 0 < (collatzStep^[j]) (5+108*q) ∧
       (collatzStep^[j]) (5+108*q) ≤ 4478976) ∨
    ∃ r < q, (collatzStep^[w.length+w.sum+a+3]) (5+108*q) = y ∧
      (collatzStep^[e+10]) (17+384*r) = y := by
  let b := protectedFloor
  have hu : 0 < u := by have := h.start_odd; omega
  have start : (collatzStep^[a+3]) (5+108*q) = u := by
    rw [Function.iterate_add_apply,three_after_seven,hx,halve_pow]
  obtain ⟨j,hj,hpos,hl⟩ | high := floor_or_product h b
  · left
    refine ⟨j+(a+3),by omega,?_⟩
    rw [Function.iterate_add_apply,start]
    exact ⟨hpos,by change (collatzStep^[j]) u < 4478977 at hl; omega⟩
  · have hc : b^w.length * 2^w.sum * (2^e*y) < b^w.length * 2^w.sum * (2^a*u) := calc
      _ = 2^e*(b^w.length*2^w.sum*y) := by ring
      _ ≤ 2^e*((3*b+1)^w.length*u) := Nat.mul_le_mul_left _ high
      _ = (2^e*(3*b+1)^w.length)*u := by ring
      _ < (b^w.length*2^(w.sum+a))*u := Nat.mul_lt_mul_of_pos_right cost hu
      _ = _ := by rw [pow_add]; ring
    have small : 2^e*y < 4+81*q := hx.symm ▸ (Nat.lt_of_mul_lt_mul_left hc)
    have visit : (collatzStep^[w.length+w.sum+a+3]) (5+108*q) = y := by
      rw [Nat.add_assoc (w.length+w.sum) a 3,Function.iterate_add_apply,start,h.ordinary]
    obtain ⟨hr,_,_,hy⟩ := read_companion visit hp small
    exact Or.inr ⟨_,hr,visit,hy⟩

/-- The protected-interval certificate supplies the finish in the floor
branch. The other branch is ready for induction on the seventeen index. -/
theorem resolves_index_of_budget {q a u y e : ℕ} {w : List ℕ} (hx : 4+81*q=2^a*u)
    (hist : History 3 u w y) (phase : alignmentPhase y=some e) (cost : budget a w e) :
    ReachesOne (17+384*q) ∨ ∃ r < q, Meet (17+384*q) (17+384*r) := by
  obtain ⟨j,_,hpos,hlim⟩ | ⟨r,hr,here,there⟩ := discharge_of_budget hx hist phase cost
  · obtain ⟨m,hm⟩ := reaches_one_through_period _ hpos hlim
    exact Or.inl ⟨m+(j+7),by rw [Function.iterate_add_apply,Function.iterate_add_apply collatzStep j 7,
      (return_17 q).1,hm]⟩
  · exact Or.inr ⟨r,hr,_,_,by rw [Function.iterate_add_apply _ _ 7 _,(return_17 q).1,here,there]⟩

/-- A least failing seventeen index would have to stay inside this halving
bound at every marked prefix, with a phase fixed by its observed endpoint. -/
theorem ceiling_at_least_failure {q a u y e : ℕ} {word : List ℕ}
    (bad : ¬ReachesOne (17+384*q)) (smaller : ∀ r < q, ReachesOne (17+384*r))
    (hx : 4+81*q=2^a*u) (h : History 3 u word y) (hp : alignmentPhase y=some e) :
    protectedFloor^word.length * 2^(word.sum+a) ≤ 2^e*(3*protectedFloor+1)^word.length := by
  by_contra! greater
  obtain hits | ⟨r,hr,hm⟩ := resolves_index_of_budget hx h hp greater
  · exact bad hits
  · exact bad (hm.reachesOne_iff.mpr (smaller r hr))

/-- Repeated two-cuts at one eventually pay any finite deficit in the
prefix, even though this test only reads the marks and the final phase. -/
private theorem budget_after_twos (a : ℕ) (w : List ℕ) :
    ∃ L, budget a (w ++ List.replicate L 2) 2 := by
  let b := protectedFloor
  let A := 3*b+1
  let c := 4*A^w.length
  let m := c+1
  have hb : 0 < b := by decide
  have ha : 0 < A := by dsimp [A]; omega
  have g : 2*A^3 ≤ (4*b)^3 := by decide +kernel
  have grow : 2^m * A^(3*m) ≤ (4*b)^(3*m) := by
    simpa only [mul_pow, ← pow_mul] using Nat.pow_le_pow_left g m
  have hc : c < 2^m := by
    have ht : m < 2^m := Nat.lt_two_pow_self
    dsimp [m] at ht ⊢
    omega
  have front : 1 ≤ b^w.length*2^(w.sum+a) :=
    Nat.mul_pos (Nat.pow_pos hb) (Nat.two_pow_pos _)
  refine ⟨3*m,?_⟩
  unfold budget
  simp only [List.length_append,List.length_replicate,List.sum_append,List.sum_replicate_nat]
  change 2^2*A^(w.length+3*m) < b^(w.length+3*m)*2^(w.sum+(3*m)*2+a)
  calc _ = c*A^(3*m) := by dsimp [c]; rw [pow_add]; ring
       _ < 2^m*A^(3*m) := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos ha)
       _ ≤ (4*b)^(3*m) := grow
       _ ≤ (b^w.length*2^(w.sum+a))*(4*b)^(3*m) := Nat.le_mul_of_pos_left _ front
       _ = _ := by
         have exp : 2^(w.sum+3*m*2+a) = 2^(w.sum+a)*4^(3*m) := by
           rw [show w.sum+3*m*2+a = (w.sum+a)+2*(3*m) by ring, pow_add 2 (w.sum+a),
             pow_mul 2 2 (3*m)]
           rfl
         rw [exp, pow_add b w.length (3*m), mul_pow 4 b (3*m)]
         ring

/-- This all-index mark condition is equivalent to unrestricted Collatz.
It contains no hitting-time or convergence premise. -/
theorem collatz_iff_eventual_budget : CollatzTarget ↔ ∀ q > 0, ∃ a u w y e,
    4+81*q=2^a*u ∧ History 3 u w y ∧ alignmentPhase y=some e ∧ budget a w e := by
  constructor
  · intro allGood q _
    obtain ⟨a,u,ho,hx⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : 4+81*q≠0)
    have hu := Nat.odd_iff.mp ho
    obtain ⟨w,hw⟩ := history_to_one hu (allGood u (by omega))
    obtain ⟨L,cost⟩ := budget_after_twos a w
    have ht (j : ℕ) : History 3 1 (List.replicate j 2) 1 := by
      induction j with
      | zero => exact .nil (by decide)
      | succ j ih =>
        rw [List.replicate_succ]
        exact .cons (by decide) (by decide) (show 3*1+1 = 2^2*1 by decide) ih
    exact ⟨a,u,_,1,2,hx,hw.append (ht L),by decide,cost⟩
  · intro enough
    apply Window.collatz_iff_seventeen_descent.mpr
    intro q
    by_cases hz : q=0
    · subst q; exact Or.inl ⟨12,by decide⟩
    · obtain ⟨a,u,w,y,e,hx,hist,phase,cost⟩ := enough q (by omega)
      exact resolves_index_of_budget hx hist phase cost

/-- A post-drop start above the checked interval joins a smaller seventeen
start already inside it. The fourth doubling is the address read. -/
theorem handoff_above_floor :
    4478976 < 5+108*43659 ∧ (collatzStep^[111]) (5+108*43659) = 24280 ∧
    alignmentPhase 24280 = some 4 ∧ smallerIndex? 43659 24280 = some 4796 ∧
    (collatzStep^[14]) (17+384*4796) = 24280 ∧ 17+384*4796 ≤ 4478976 := by decide +kernel

theorem converges_by_lower_companion : ReachesOne (17+384*43659) := by
  obtain ⟨_,hv,_,report,_,hcap⟩ := handoff_above_floor
  obtain ⟨_,j,_,hm⟩ := reported_handoff hv report
  exact (show Meet (17+384*43659) (17+384*4796) from ⟨118,j,hm⟩).reachesOne_iff.mpr
    (reaches_one_through_period _ (by decide) hcap)

end CollatzMarks.Handoff
