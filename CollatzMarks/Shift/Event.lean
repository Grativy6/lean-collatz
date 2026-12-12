import CollatzMarks.Shift.SwapPrice

/-! Interface to the two original Roll.Return constructors only.
The swap clock d measures ordinary updates after the single-even exit.
-/
namespace CollatzMarks.ShiftPrice.Swap
open Origin RunPair Roll TernaryPrice Reverse

open private growth from CollatzMarks.Origin

structure Event (n q r d w : ℕ) : Prop where
  src : Source q n r
  edge : Return q d w
  clock : 2*r+d=28
  big : 4478976<n
  old : n%27 ∈ Guards.ternary
  prior : Rewind.unresolved q r
  test : Front.test q r

theorem event_of_front {H q d w : ℕ} (prior : Front.retained H q)
    (edge : Return q d w) (clock : 2*Exit.excess q + d=28) :
    Event (Exit.start q) q (Exit.excess q) d w := by
  have old := prior.1.1
  exact ⟨(exact_source _ _ _).mp (Exit.read_source old),edge,clock,
    old.2.1,old.2.2.2.1,prior.2.1,prior.2.2.1⟩

variable {n q r d w : ℕ}

theorem Event.links (event : Event n q r d w) :
    (r=10 ∧ d=8 ∧ Link .a n (2*w+1)) ∨
    (r=8 ∧ d=12 ∧ Link .b n (2*w+1)) := by
  obtain ⟨ph,u,a,b⟩ := event.src
  have odd : n%2=1 := by unfold phase at ph;omega
  rcases Front.two_left event.edge event.clock event.prior with
    ⟨rfl,rfl,rem,land⟩|⟨rfl,rfl,rem,land⟩
  · refine .inl ⟨rfl,rfl,event.big,odd,event.old,by clear * - w;omega,?_⟩
    clear * - a b rem land
    norm_num [addend] at a b ⊢
    omega
  · refine .inr ⟨rfl,rfl,event.big,odd,event.old,by clear * - w;omega,?_⟩
    clear * - a b rem land
    norm_num [addend] at a b ⊢
    omega

theorem Event.stays (event : Event n q r d w) :
    ∀ j≤64, 2*w+1≤(shortcut^[j]) (2*w+1) :=
  (Front.test_iff event.prior).mp event.test _ _ event.edge event.clock

/-- A meeting with the odd parent itself, with both ordinary clocks. -/
theorem Event.land (event : Event n q r d w) :
    (collatzStep^[33]) n=(collatzStep^[2]) (2*w+1) := by
  obtain ⟨_,up,base,_,_⟩ := Origin.replay (unique event.src)
  have begin := Rewind.through_odds (growth up)
  rw [base] at begin
  have exit : (collatzStep^[2*r+5]) n=Roll.left q := by
    rw [show 2*r+5=2*(r+2)+1 by omega,Function.iterate_succ_apply',begin,Roll.left]
    simp [collatzStep,Nat.even_iff,show (36*q+26)%2=0 by omega]
    omega
  rw [show 33=d+(2*r+5) by have := event.clock;omega,Function.iterate_add_apply,exit,Trade.parent_hit]
  exact event.edge.swap.1

/-- The shared value at step 33 is odd, so the preceding halving on
both paths is forced. -/
theorem Event.one_step (event : Event n q r d w) :
    (collatzStep^[32]) n=collatzStep (2*w+1) := by
  have high : n<2*w+1 := by
    rcases event.links with ⟨_,_,a⟩|⟨_,_,a⟩ <;> exact a.high
  have big := event.big
  have stay := event.stays 2 (by decide)
  have odd : (collatzStep^[2]) (2*w+1)%2=1 := by
    rw [Trade.parent_hit,Roll.right]
    change 2*w+1 ≤ shortcut (shortcut (2*w+1)) at stay
    simp [shortcut] at stay
    split_ifs at stay <;> omega
  have parent {x y : ℕ} (e : collatzStep x=y) (ho : y%2=1) : x=2*y := by
    simp only [collatzStep,Nat.even_iff] at e
    split at e <;> omega
  have eq : collatzStep ((collatzStep^[32]) n)=(collatzStep^[2]) (2*w+1) := by
    rw [← Function.iterate_succ_apply' collatzStep 32]; exact event.land
  exact (parent eq odd).trans (parent (x:=collatzStep (2*w+1)) rfl odd).symm

private theorem below18 {p R : ℕ} (h : Direct p R) (cap : R≤18) : Direct p 18 := by
  obtain ⟨x,lt,u,j,hit,c⟩ := h
  exact ⟨x,lt,u,j,hit,c.trans cap⟩

/-- This is an exact test on all original returns surviving the previous
filter at this cost. In particular family B admits no such price. -/
theorem Event.read (event : Event n q r d w) {R : ℕ} (cap : R≤18) :
    (Direct (2*w+1) R ↔ r=10 ∧ options n R) ∧
    (Reach n (2*w+1) R ↔ r=10 ∧ options n R) := by
  rcases event.links with ⟨rfl,_,link⟩|⟨rfl,_,link⟩
  · simpa using all_prices link cap
  · have no (h : Direct (2*w+1) R) := impossible_b link (below18 h cap)
    exact ⟨iff_of_false no (by omega),iff_of_false (fun h ↦ no (below link h)) (by omega)⟩

theorem Event.recover (event : Event n q r d w) (h : r=10 ∧ options n 18) :
    RunPair.Settled n :=
  attach (j:=1) event.one_step ((event.read (by decide : 18≤18)).2.mpr h)

theorem Event.second_clock (event : Event n q r d w) {price steps : ℕ}
    (law : Exact n (2*w+1) price steps) :
    ∃ x<n, x%3≠0 ∧ (collatzStep^[steps]) x=2*w+1 ∧
      (collatzStep^[32]) n=(collatzStep^[steps+1]) x ∧ oddMoves x (steps+1)=price+1 := by
  obtain ⟨x,small,u,hit,c⟩ := law.1
  refine ⟨x,small,u,hit,?_,?_⟩
  · rw [Function.iterate_succ_apply' collatzStep steps x,hit,event.one_step]
  · rw [oddMoves,hit,c];simp [oddUpdate]

end CollatzMarks.ShiftPrice.Swap
