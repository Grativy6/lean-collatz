import CollatzMarks
import FormalConjectures.ErdosProblems.«1135»
import Lean.Util.CollectAxioms

/-! This optional client lives outside the independent library. It tests the actual
pinned benchmark definitions and uses only definitions and theorem *types* from it. -/
namespace CollatzMarksCompatibility

example : CollatzMarks.collatzStep = CollatzConjecture.collatzStep := rfl
example : CollatzMarks.CollatzTarget = (type_of% CollatzConjecture.collatz_conjecture) := rfl
example : CollatzMarks.CollatzTarget = (type_of% Erdos1135.erdos_1135) := rfl

theorem specimen : (CollatzConjecture.collatzStep^[162]) 21859 = 1 :=
  CollatzMarks.specimen_reaches_one

theorem conditional (h : CollatzMarks.RemainingDescent) : type_of% Erdos1135.erdos_1135 :=
  CollatzMarks.collatz_iff_remaining.mpr h

/-- The concrete descending family uses the actual benchmark step. -/
theorem returns_seven (q : ℕ) :
    (CollatzConjecture.collatzStep^[7]) (17 + 384 * q) = 5 + 108 * q :=
  (CollatzMarks.return_17 q).1

/-- The remaining return obligation is an explicit hypothesis on the exact benchmark target. -/
theorem return_conditional (h : ∀ n : ℕ, n % 12 = 5 → n % 96 ≠ 77 → n % 384 ≠ 17 →
    CollatzMarks.SmallerReturn n) : type_of% CollatzConjecture.collatz_conjecture :=
  CollatzMarks.collatz_iff_remaining_returns.mpr h

/-- Each verified predecessor supplies the actual existential witness demanded at its start. -/
theorem accepted_start (t : ℕ) :
    ∃ s, (CollatzConjecture.collatzStep^[s]) (CollatzMarks.preimage21859 t) = 1 :=
  ⟨6 * t + 169, (CollatzMarks.preimage21859_first_hit t).1⟩

example : (CollatzConjecture.collatzStep^[169]) 466325 = 1 :=
  (CollatzMarks.preimage21859_first_hit 0).1

/-- The starting hypothesis in a contradiction proof of the exact benchmark target. -/
theorem contradiction_start : (¬ (type_of% CollatzConjecture.collatz_conjecture)) ↔
    ∃ n, CollatzMarks.LeastFailingReturn n :=
  CollatzMarks.counterexample_start_iff

theorem from_no_counterexample (h : ∀ n, ¬CollatzMarks.LeastFailingReturn n) :
    type_of% Erdos1135.erdos_1135 :=
  CollatzMarks.collatz_of_no_least_failing_return h


/-- Nine ordinary benchmark steps rule out a whole family of possible least failures. -/
theorem smaller_ancestor (q : ℕ) :
    (CollatzConjecture.collatzStep^[9]) (233 + 384 * q) = 593 + 972 * q :=
  (CollatzMarks.ancestors_at_593 q).ordinary

/-- A later ordinary return supplies a smaller checkpoint after an initial rise at q = 0. -/
theorem later_return (q : ℕ) :
    (CollatzConjecture.collatzStep^[19]) (7289 + 49152 * q) = 3893 + 26244 * q :=
  (CollatzMarks.later_return_7289 q).1

/-- A proof for every quotient at every surviving address suffices for the benchmark. -/
theorem from_addresses
    (h : ∀ a < 4478976, CollatzMarks.DyadicCandidate a → CollatzMarks.TernaryCandidate a →
      ∀ q : ℕ, ¬CollatzMarks.LeastFailingReturn (a + 4478976 * q)) :
    type_of% CollatzConjecture.collatz_conjecture :=
  CollatzMarks.collatz_iff_no_failing_address.mpr h

/-- The finite certificate uses the benchmark's own ordinary Collatz step. -/
theorem entire_period (n : ℕ) (hn : 0 < n) (hlim : n ≤ 4478976) :
    ∃ t, (CollatzConjecture.collatzStep^[t]) n = 1 :=
  CollatzMarks.reaches_one_through_period n hn hlim

theorem two_starts (q : ℕ) : (CollatzConjecture.collatzStep^[12]) (321 + 512*q) =
    (CollatzConjecture.collatzStep^[12]) (309 + 512*q) :=
  (CollatzMarks.parallel_twelve q).1.trans (CollatzMarks.parallel_twelve q).2.symm

theorem single_address (h : ∀ q, CollatzMarks.ReachesOne (17 + 384*q)) :
    type_of% CollatzConjecture.collatz_conjecture :=
  CollatzMarks.Progression.collatz_iff_seventeen.mpr h

/-- The two finite search clocks refer to the actual ordinary benchmark step. -/
theorem finite_meeting_limit (T B : ℕ) :
    ∃ q ≥ B, CollatzMarks.ReachesOne (17+384*q) ∧
      (∀ i ≤ T, (CollatzConjecture.collatzStep^[i]) (17+384*q) ≠ 1) ∧
      ∀ r < q, ∀ i ≤ T, ∀ j ≤ T,
        (CollatzConjecture.collatzStep^[i]) (17+384*q) ≠
          (CollatzConjecture.collatzStep^[j]) (17+384*r) :=
  CollatzMarks.Window.seventeen_needs_unbounded_search T B

/-- Every index of the form eight times t supplies an ordinary meeting. -/
theorem eight_six_handoff (t : ℕ) :
    (CollatzConjecture.collatzStep^[6]) (5+108*(8*t)) =
      (CollatzConjecture.collatzStep^[10]) (17+384*(6*t)) :=
  CollatzMarks.Handoff.eight_to_six t

theorem higher_index_finish : ∃ t, (CollatzConjecture.collatzStep^[t]) (17+384*43659) = 1 :=
  CollatzMarks.Handoff.converges_by_lower_companion

/-- All indices still have to supply a marked history exceeding the budget. -/
theorem from_eventual_marks (h : ∀ q > 0, ∃ a u w y e,
    4+81*q=2^a*u ∧ CollatzMarks.History 3 u w y ∧ CollatzMarks.Handoff.alignmentPhase y=some e ∧
      CollatzMarks.Handoff.budget a w e) : type_of% CollatzConjecture.collatz_conjecture :=
  CollatzMarks.Handoff.collatz_iff_eventual_budget.mpr h

/-- Neither direct nor delayed ancestry to any of the first 42 states
can come from a smaller checkpoint. -/
theorem earliest_meeting_lower_bound (i : ℕ) (hi : i < 42) (p : ℕ) (hl : p < 236201)
    (hp : p%12=5) (j : ℕ) :
    (CollatzConjecture.collatzStep^[i]) 236201 ≠ (CollatzConjecture.collatzStep^[j]) p :=
  CollatzMarks.Reverse.first_possible_meeting.1 i hi p hl hp j

theorem fourteen_odd_family (t : ℕ) :
    (CollatzConjecture.collatzStep^[36]) (12411818153+25769803776*t) =
      236201+4478976*(3160+6561*t) :=
  (CollatzMarks.Reverse.direct_family t).2.2.1

theorem direct_budget_iff (k : ℕ) :
    (∃ p < 236201+4478976*k, p%12=5 ∧ ∃ j : ℕ,
      (CollatzConjecture.collatzStep^[j]) p=236201+4478976*k ∧
        CollatzMarks.Reverse.oddMoves p j ≤ 14) ↔ k%6561=3160 :=
  CollatzMarks.Reverse.direct_iff k

/-- The finite classification and the obstruction to a fixed budget address
different questions. The second allows the reverse clock j to be unbounded. -/
theorem arbitrary_reverse_cost (F R B : ℕ) :
    ∃ n > B, n%4478976=236201 ∧ CollatzMarks.Meet n 1 ∧
      (∃ p < n, p%12=5 ∧ ∃ j, (CollatzConjecture.collatzStep^[j]) p=n) ∧
      ∀ i ≤ F, ∀ p < n, p%12=5 → ∀ j : ℕ,
        (CollatzConjecture.collatzStep^[i]) n = (CollatzConjecture.collatzStep^[j]) p →
          R < CollatzMarks.Reverse.oddMoves p j :=
  CollatzMarks.Reverse.unbounded_reverse_depth (target:=1) (by decide) F R B

/-- The exact-price result on the ordinary reference clock, expanded
to show both quantifiers over time and the bound on the smaller source. -/
theorem exact_window_price {C : ℕ} (hc : 10 ≤ C) (B : ℕ) :
    ∃ k₀ stride i : ℕ, k₀ ≥ B ∧ 0 < stride ∧
      (∃ t, (CollatzConjecture.collatzStep^[t]) (236201+4478976*k₀)=1) ∧
      ∀ t : ℕ, let n := 236201+4478976*(k₀+stride*t)
               ∃ y, n<y ∧ y%2=1 ∧ (CollatzConjecture.collatzStep^[i]) n=y ∧
          (∀ a ≤ i, (CollatzConjecture.collatzStep^[a]) n ≠ 1 ∧
            ∀ p < n, p%12=5 → ∀ j, (CollatzConjecture.collatzStep^[a]) n =
              (CollatzConjecture.collatzStep^[j]) p → C ≤ CollatzMarks.Reverse.oddMoves p j) ∧
          ∃ p<n, p%12=5 ∧ ∃ j, (CollatzConjecture.collatzStep^[j]) p=y ∧
            CollatzMarks.Reverse.oddMoves p j = C := by
  obtain ⟨k,d,i,hk,hd,comp,all⟩ :=
    CollatzMarks.Reverse.exact_progression (target:=1) hc B (by decide)
  exact ⟨k,d,i,hk,hd,comp.reachesOne_iff.mpr ⟨0,rfl⟩,all⟩

/-- Reading a low score on a residue class yields a hit or an actual
meeting on the ordinary reference map, including all higher lifts. -/
theorem low_handoff {a k r : ℕ} (pos : 0 < a+4478976*k)
    (low : k % 2^(8*r) ∉ CollatzMarks.Thin.remaining a r) :
    (∃ t, (CollatzConjecture.collatzStep^[t]) (a+4478976*k)=1) ∨
    ∃ p < a+4478976*k, p%12=5 ∧ ∃ t j, (CollatzConjecture.collatzStep^[t]) (a+4478976*k) =
      (CollatzConjecture.collatzStep^[j]) p :=
  CollatzMarks.Thin.outside_resolves pos low

/-- This is the remaining quantifier. The number of bits may depend on k. -/
theorem all_exit_iff : (type_of% CollatzConjecture.collatz_conjecture) ↔
    ∀ a < 4478976, ∀ k, CollatzMarks.Refined.Candidate (a+4478976*k) →
      ∃ b, k % 2^(8*CollatzMarks.Thin.blocks b) ∉
        CollatzMarks.Thin.remaining a (CollatzMarks.Thin.blocks b) :=
  CollatzMarks.Thin.collatz_iff_exit

theorem price_ten (k : ℕ) (hit : k % 2^57=100370811981265126) :
    (∃ p < 236201+4478976*k, p%12=5 ∧ ∃ j,
      (CollatzConjecture.collatzStep^[110]) (236201+4478976*k) =
      (CollatzConjecture.collatzStep^[j]) p ∧ CollatzMarks.Reverse.oddMoves p j=10) ∧
    ∀ t ≤ 110, ∀ p < 236201+4478976*k, p%12=5 → ∀ j,
      (CollatzConjecture.collatzStep^[t]) (236201+4478976*k) =
      (CollatzConjecture.collatzStep^[j]) p → 10 ≤ CollatzMarks.Reverse.oddMoves p j := by
  obtain ⟨y,_,_,arrive,all,small,hp,hf,j,comp,cost⟩ :=
    (CollatzMarks.Reverse.LinearExit.Example.ten_family (k:=k) hit).1
  exact ⟨⟨small,hp,hf,j,arrive.trans comp.symm,cost⟩,fun t ht => (all t ht).2⟩

/-- The 352-bit elimination comes with a short, genuine companion
on the reference step. The original start can be arbitrarily large. -/
theorem explicit_low_meeting {a k : ℕ} (hk : 0 < k)
    (candidate : CollatzMarks.Refined.Candidate (a+4478976*k))
    (low : k % 2^352 ∉ CollatzMarks.Thin.remaining a 44) :
    ∃ p i j : ℕ, p%12=5 ∧ 3*p<2*(a+4478976*k) ∧ i≤587 ∧ j≤8 ∧
      CollatzMarks.Reverse.oddMoves p j=1 ∧
      (CollatzConjecture.collatzStep^[i]) (a+4478976*k) =
        (CollatzConjecture.collatzStep^[j]) p :=
  CollatzMarks.Reverse.Prices.low_to_companion hk candidate low

/-- Both clocks agree with the reference definitions. -/
private theorem same_shortcut :
    CollatzConjecture.collatzShortcut = CollatzMarks.shortcut := by
  funext n
  simp only [CollatzConjecture.collatzShortcut,CollatzMarks.shortcut,Nat.even_iff]

theorem checked_cycle (n p : ℕ) (hn : 2<n) (hp : 0<p)
    (ret : (CollatzConjecture.collatzShortcut^[p]) n=n) :
    15241 ≤ p ∧ 9616 ≤ CollatzMarks.Thin.odds p n := by
  rw [same_shortcut] at ret
  exact CollatzMarks.Cycle.minimum_period hn hp ret

theorem ordinary_cycle (n p : ℕ) (hn : 4<n) (hp : 0<p)
    (ret : (CollatzConjecture.collatzStep^[p]) n=n) : 24857 ≤ p :=
  CollatzMarks.Cycle.ordinary_period hn hp ret

/-- The reference's 71-bit verification and its period statement enter
the type only. The second premise is an additional open obligation. -/
theorem period_from_tests
    (floor : type_of% CollatzConjecture.collatz_conjecture_of_le_two_pow_71)
    (sweep : ∀ x ∈ CollatzMarks.Cycle.potential, ∃ j, (CollatzConjecture.collatzShortcut^[j]) x<x) :
    type_of% CollatzConjecture.le_period_collatzShortcut := by
  intro n hn p hp ret
  rw [same_shortcut] at ret sweep
  exact CollatzMarks.Cycle.from_tests floor sweep hn hp ret

theorem exception_counts
    (floor : type_of% CollatzConjecture.collatz_conjecture_of_le_two_pow_71)
    {n p : ℕ} (hn : 2<n) (hp : 0<p)
    (ret : (CollatzConjecture.collatzShortcut^[p]) n=n) (short : p<217976794617) :
    p=114208327604 ∧ CollatzMarks.Thin.odds p n=72057431991 ∧
      13012221340 ≤ CollatzMarks.Cycle.minima n p := by
  rw [same_shortcut] at ret
  exact CollatzMarks.Cycle.sole_exception floor hn hp ret short

/-- The local minimum count is the actual filter in the reference m-cycle. -/
theorem period_of_minimum_count
    (floor : type_of% CollatzConjecture.collatz_conjecture_of_le_two_pow_71)
    {m n : ℕ} (few : m<13012221340) (hn : 2<n) (cycle : CollatzConjecture.IsMCycle m n) :
    ∃ p, 217976794617 ≤ p ∧ (CollatzConjecture.collatzShortcut^[p]) n=n ∧
      ((List.range p).map (CollatzConjecture.collatzShortcut^[·] n)).Nodup := by
  obtain ⟨_,p,hp,ret,distinct,dips⟩ := cycle
  refine ⟨p,?_,ret,distinct⟩
  rw [same_shortcut] at ret dips
  apply CollatzMarks.Cycle.period_if_few_minima floor hn hp ret
  exact lt_of_eq_of_lt dips few

theorem finite_tail (n : ℕ) (pos : 0<n) :
    (∃ i, (CollatzConjecture.collatzStep^[i]) n=1) ↔
    ∃ j N, N<15241 ∧ CollatzMarks.Carry.Code ((CollatzConjecture.collatzShortcut^[j]) n) N := by
  rw [same_shortcut]
  exact CollatzMarks.Carry.tail_iff pos

/-- No clock bound is imposed on either side of the pair question. -/
theorem same_pair_question : (type_of% CollatzConjecture.collatz_conjecture) ↔
    ∀ q : ℕ, ∃ i j : ℕ, (CollatzConjecture.collatzStep^[i]) (18*q+13) =
      (CollatzConjecture.collatzStep^[j]) (3*q+2) :=
  CollatzMarks.RunPair.collatz_iff_pairs

theorem same_transfer : (type_of% Erdos1135.erdos_1135) ↔
    ∀ q : ℕ, (∃ j : ℕ, (CollatzConjecture.collatzStep^[j]) (3*q+2)=1) →
      ∃ i : ℕ, (CollatzConjecture.collatzStep^[i]) (18*q+13)=1 :=
  CollatzMarks.RunPair.collatz_iff_transfer

theorem period_from_unit_tests
    (floor : type_of% CollatzConjecture.collatz_conjecture_of_le_two_pow_71)
    (tests : ∀ x ∈ CollatzMarks.RunPair.remaining, CollatzMarks.RunPair.Settled x) :
    type_of% CollatzConjecture.le_period_collatzShortcut := by
  intro n hn p hp ret
  rw [same_shortcut] at ret
  exact CollatzMarks.RunPair.period floor tests hn hp ret

theorem by_three :
    (∃ i ≤ 3, ∃ p < 236201, p%3≠0 ∧ ∃ j : ℕ,
      (CollatzConjecture.collatzStep^[i]) 236201=(CollatzConjecture.collatzStep^[j]) p) ∧
    ¬ (∃ i ≤ 3, ∃ p < 236201, p%12=5 ∧ ∃ j : ℕ,
      (CollatzConjecture.collatzStep^[i]) 236201=(CollatzConjecture.collatzStep^[j]) p) :=
  ⟨(CollatzMarks.RunPair.three_clocks 3).2.1.mpr le_rfl,
    fun h => (by decide : ¬42≤3) ((CollatzMarks.RunPair.three_clocks 3).2.2.mp h)⟩

/-- Exact comparison of the decoded transfer against the original,
allowing the inspection depth to depend on the exit parameter. -/
theorem decoded_transfer (depth : ℕ → ℕ) :
    (type_of% CollatzConjecture.collatz_conjecture) ↔
    ∀ q, CollatzMarks.Exit.Pass (depth q) q →
      (∃ i : ℕ, (CollatzConjecture.collatzStep^[i]) (3*q+2)=1) →
      ∃ j : ℕ, (CollatzConjecture.collatzStep^[j]) (18*q+13)=1 :=
  CollatzMarks.Exit.transfer depth

theorem fixed_exit : (type_of% Erdos1135.erdos_1135) ↔
    ∀ q, ∃ d, ¬CollatzMarks.Exit.Pass d q :=
  CollatzMarks.Exit.fixed

theorem count_preserves_question (d a b B : ℕ) (s : CollatzMarks.Exit.Side) :
    (type_of% Erdos1135.erdos_1135) ↔
    ∃ f : ℕ → Prop, ∀ q≥B, (∀ i≤d, CollatzMarks.Exit.Pass i q) →
      (f (q%(2^a*3^b)) ↔ ∃ j : ℕ,
        (CollatzConjecture.collatzStep^[j]) (CollatzMarks.Exit.value s q)=1) :=
  CollatzMarks.Exit.decoder d a b B s

theorem period_from_joint
    (floor : type_of% CollatzConjecture.collatz_conjecture_of_le_two_pow_71)
    (tests : ∀ n ∈ CollatzMarks.Guards.pending.filter (fun x =>
      ¬ CollatzMarks.PrefixCut.paired x), CollatzMarks.RunPair.Settled n) :
    type_of% CollatzConjecture.le_period_collatzShortcut := by
  intro n hn p hp ret
  rw [same_shortcut] at ret
  exact CollatzMarks.JointCut.joint_period floor tests hn hp ret

/-- A later trade may need the reverse implication. Its direction
is fixed by the parity of the actual number of swaps. -/
theorem directed_end (depth : ℕ → ℕ) :
    (type_of% CollatzConjecture.collatz_conjecture) ↔
    ∀ k w, CollatzMarks.Front.Ticket depth k w → CollatzMarks.Front.direction k w :=
  CollatzMarks.Front.terminal depth

theorem start_test (depth : ℕ → ℕ) :
    (type_of% Erdos1135.erdos_1135) ↔
    ∀ q, CollatzMarks.Front.retained (depth q) q →
      (∃ i : ℕ, (CollatzConjecture.collatzStep^[i]) (3*q+2)=1) →
      ∃ j : ℕ, (CollatzConjecture.collatzStep^[j]) (18*q+13)=1 :=
  CollatzMarks.Front.transfer depth

theorem arbitrary_clocks :
    (type_of% CollatzConjecture.collatz_conjecture) ↔
    ∀ q, CollatzMarks.Crossing.Separate q →
      ((∃ i : ℕ, (CollatzConjecture.collatzStep^[i]) (18*q+13)=1) ↔
       ∃ j : ℕ, (CollatzConjecture.collatzStep^[j]) (3*q+2)=1) :=
  CollatzMarks.Crossing.reduced

theorem ten_digit_test :
    (type_of% Erdos1135.erdos_1135) ↔
    ∀ q, q%1024 ∈ CollatzMarks.Crossing.remaining 10 →
      ((∃ i : ℕ, (CollatzConjecture.collatzStep^[i]) (18*q+13)=1) ↔
       ∃ j : ℕ, (CollatzConjecture.collatzStep^[j]) (3*q+2)=1) :=
  CollatzMarks.Crossing.survivors_iff 10

theorem period_from_parent_tests
    (floor : type_of% CollatzConjecture.collatz_conjecture_of_le_two_pow_71)
    (tests : ∀ n ∈ CollatzMarks.TernaryPrice.Count.old.filter (fun x =>
      ¬CollatzMarks.TernaryPrice.Count.cleared x), CollatzMarks.RunPair.Settled n) :
    type_of% CollatzConjecture.le_period_collatzShortcut := by
  intro n hn p hp ret
  rw [same_shortcut] at ret
  exact CollatzMarks.TernaryPrice.Count.period floor tests hn hp ret

theorem wide_transfer (depth : ℕ → ℕ) :
    (type_of% Erdos1135.erdos_1135) ↔
    ∀ q, CollatzMarks.Wide.retained (depth q) q →
      (∃ i : ℕ, (CollatzConjecture.collatzStep^[i]) (3*q+2)=1) →
      ∃ j : ℕ, (CollatzConjecture.collatzStep^[j]) (18*q+13)=1 :=
  CollatzMarks.Wide.transfer depth

theorem grouped_ordinary : (type_of% CollatzConjecture.collatz_conjecture) ↔
    ∀ n : ℕ, 0<n → CollatzMarks.Cluster.reduce n=n →
    ∃ k, (CollatzMarks.Cluster.nextRep^[k]) n=1 :=
  CollatzMarks.Cluster.reduced_target

theorem grouped_descent (depth : ℕ → ℕ) :
    (type_of% Erdos1135.erdos_1135) ↔
    ∀ q, CollatzMarks.Cluster.retained (depth q) q →
      ∃ k, CollatzMarks.Cluster.best ((CollatzMarks.Cluster.jump^[k]) (27*q+20)) <
        CollatzMarks.Exit.start q :=
  CollatzMarks.Cluster.descent depth

theorem grouped_terminal (depth extra : ℕ → ℕ) :
    (type_of% CollatzConjecture.collatz_conjecture) ↔
    ∀ k w, CollatzMarks.Receiver.Ticket depth extra k w → CollatzMarks.Front.direction k w :=
  CollatzMarks.Receiver.terminal depth extra

theorem price_reduction (depth : ℕ → ℕ) :
    (type_of% Erdos1135.erdos_1135) ↔
    ∀ q, CollatzMarks.Cluster.retained (depth q) q →
      CollatzMarks.Receiver.answer (CollatzMarks.Exit.start q)=false →
      ∃ k, CollatzMarks.Cluster.Repeated.pick
        ((CollatzMarks.Cluster.jump^[k]) (27*q+20)) < CollatzMarks.Exit.start q :=
  CollatzMarks.Receiver.remaining depth

theorem all_depth_price (depth : ℕ → ℕ) :
    (type_of% Erdos1135.erdos_1135) ↔
    ∀ q, CollatzMarks.Cluster.retained (depth q) q → ¬CollatzMarks.APath.Ever q →
      (∃ i : ℕ, (CollatzConjecture.collatzStep^[i]) (3*q+2)=1) →
      ∃ j : ℕ, (CollatzConjecture.collatzStep^[j]) (18*q+13)=1 :=
  CollatzMarks.APath.terminal depth

theorem after_short_test (depth window : ℕ → ℕ) :
    (type_of% Erdos1135.erdos_1135) ↔
    ∀ q, CollatzMarks.Cluster.retained (depth q) q → ¬CollatzMarks.APath.Ever q →
      CollatzMarks.ShortReturn.quiet (CollatzMarks.Exit.start q) (window q) →
      ∃ k, CollatzMarks.Cluster.Repeated.pick
        (CollatzMarks.Cluster.Repeated.arrival (k+1) (CollatzMarks.Exit.start q)) <
        CollatzMarks.Exit.start q :=
  CollatzMarks.ShortReturn.reduced depth window

theorem after_mirror (depth window : ℕ → ℕ) :
    (type_of% Erdos1135.erdos_1135) ↔
    ∀ q, CollatzMarks.Cluster.retained (depth q) q → ¬CollatzMarks.APath.Ever q →
      CollatzMarks.ShortReturn.quiet (CollatzMarks.Exit.start q) (window q) →
      ¬CollatzMarks.Mirror.found (CollatzMarks.Exit.start q) (window q) →
      ∃ k, CollatzMarks.Cluster.Repeated.pick
        (CollatzMarks.Cluster.Repeated.arrival (k+1) (CollatzMarks.Exit.start q)) <
        CollatzMarks.Exit.start q :=
  CollatzMarks.Mirror.remaining depth window

theorem long_partners (r depth window B : ℕ) (pos : 0<r) :
    (type_of% Erdos1135.erdos_1135) ↔
    ∀ v p j, B<CollatzMarks.Mirror.start v →
      CollatzMarks.LongReturn.Survives depth window (CollatzMarks.Mirror.start v) →
      CollatzMarks.LongReturn.Return v r (r+1) p j →
      ∃ i : ℕ, (CollatzConjecture.collatzStep^[i]) p=1 :=
  CollatzMarks.LongReturn.partner_target r depth window B pos

theorem after_long (depth window : ℕ → ℕ) {ι : Type} {r R : ι → ℕ}
    (lines : ∀ i, CollatzMarks.LongReturn.Line (r i) (R i)) :
    (type_of% CollatzConjecture.collatz_conjecture) ↔
      ∀ n, CollatzMarks.LongReturn.Survives (depth n) (window n) n →
        (∀ i, ¬(lines i).accepts n) →
        ∃ k, CollatzMarks.Cluster.Repeated.pick
          (CollatzMarks.Cluster.Repeated.arrival (k+1) n)<n :=
  CollatzMarks.LongReturn.remaining depth window lines

theorem after_quotient (depth window : ℕ → ℕ) {ι : Type} {r R : ι → ℕ}
    (lines : ∀ i, CollatzMarks.LongReturn.Line (r i) (R i)) :
    (type_of% Erdos1135.erdos_1135) ↔
      ∀ n, CollatzMarks.LongReturn.Survives (depth n) (window n) n →
        (∀ i, ¬(lines i).accepts n) → ¬CollatzMarks.Alternates.catches n →
        ∃ k, CollatzMarks.Cluster.Repeated.pick
          (CollatzMarks.Cluster.Repeated.arrival (k+1) n)<n :=
  CollatzMarks.Alternates.remaining depth window lines

/-- Neither a single orbit nor the conditional implication alone inhabits the universal target. -/
example : True := by
  have refinement := CollatzMarks.Alternates.useful (d:=16) (by decide +kernel) 131 51 0
  fail_if_success have : type_of% Erdos1135.erdos_1135 := refinement
  have price := long_partners 17 131 51 0 (by decide)
  have examples := CollatzMarks.LongReturn.family 17 17 0 (by decide) (by decide) (by decide)
  fail_if_success have : type_of% Erdos1135.erdos_1135 := price
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := examples
  fail_if_success have : type_of% Erdos1135.erdos_1135 := (after_mirror (fun _ => 131) (fun _ => 51))
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := (CollatzMarks.Mirror.useful 131 51 0)
  fail_if_success have : type_of% Erdos1135.erdos_1135 :=
    after_short_test (fun _ => 131) (fun _ => 51)
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture :=
    CollatzMarks.ShortReturn.arbitrary_wait .large 131 51 0
  fail_if_success have : type_of% Erdos1135.erdos_1135 := all_depth_price (fun _ => 131)
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture :=
    CollatzMarks.APath.any_checkpoint 131 2 0 (Nat.zero_lt_succ 1)
  fail_if_success have : type_of% Erdos1135.erdos_1135 := price_reduction (fun _ => 131)
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := grouped_ordinary
  fail_if_success have : type_of% Erdos1135.erdos_1135 := grouped_descent (fun _ => 23)
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture :=
    grouped_terminal (fun _ => 23) (fun _ => 0)
  fail_if_success have : type_of% Erdos1135.erdos_1135 := wide_transfer (fun _ => 6)
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := directed_end (fun _ => 10)
  fail_if_success have : type_of% Erdos1135.erdos_1135 := arbitrary_clocks
  fail_if_success have : type_of% CollatzConjecture.le_period_collatzShortcut := period_from_parent_tests
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := fixed_exit
  fail_if_success have : type_of% Erdos1135.erdos_1135 := CollatzMarks.Exit.uniform 0 17
  fail_if_success have : type_of% CollatzConjecture.le_period_collatzShortcut := period_from_joint
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := same_pair_question
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := same_transfer
  fail_if_success have : type_of% CollatzConjecture.le_period_collatzShortcut := period_from_unit_tests
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := specimen
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := return_conditional
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := from_addresses
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := entire_period
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := single_address
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := from_eventual_marks
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := exact_window_price (Nat.le_refl 10) 0
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := all_exit_iff
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := CollatzMarks.Thin.below_one_parent
  fail_if_success have : type_of% CollatzConjecture.le_period_collatzShortcut := period_from_tests
  fail_if_success have : type_of% CollatzConjecture.collatz_conjecture := checked_cycle
  trivial

open Lean Elab Command in
run_cmd do
  for reference in [``CollatzConjecture.collatz_conjecture, ``Erdos1135.erdos_1135] do
    logInfo m!"Pinned reference {reference} | {← collectAxioms reference}"
  for claim in [``specimen, ``conditional, ``returns_seven, ``return_conditional,
      ``accepted_start, ``contradiction_start, ``from_no_counterexample,
      ``smaller_ancestor, ``later_return, ``from_addresses, ``entire_period, ``two_starts, ``single_address, ``finite_meeting_limit,
      ``eight_six_handoff, ``higher_index_finish, ``from_eventual_marks,
      ``earliest_meeting_lower_bound, ``fourteen_odd_family, ``direct_budget_iff,
      ``arbitrary_reverse_cost, ``exact_window_price,
      ``low_handoff, ``all_exit_iff, ``price_ten, ``explicit_low_meeting,
      ``checked_cycle, ``ordinary_cycle, ``period_from_tests, ``exception_counts,
      ``period_of_minimum_count, ``finite_tail, ``same_pair_question, ``same_transfer,
      ``period_from_unit_tests, ``by_three, ``decoded_transfer, ``fixed_exit,
      ``count_preserves_question, ``period_from_joint, ``directed_end, ``start_test,
      ``arbitrary_clocks, ``ten_digit_test, ``period_from_parent_tests, ``wide_transfer,
      ``grouped_ordinary, ``grouped_descent, ``grouped_terminal, ``price_reduction, ``all_depth_price, ``after_short_test, ``after_mirror, ``long_partners, ``after_long, ``after_quotient] do
    let deps ← collectAxioms claim
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{claim} depends on unexpected axiom {ax}"
    logInfo m!"{claim} | {deps}"

end CollatzMarksCompatibility
