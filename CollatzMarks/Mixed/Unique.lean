import CollatzMarks.Mixed.Chain

/-! At the combined clocks a live chain either gives the same
reading on both sides or one strictly increasing jump. If two
different switch positions both work alone at their prescribed
splits, the whole chain can be erased at those combined clocks. -/
namespace CollatzMarks.Phase
open Stitch

variable {sites : ℕ → Prop} {x y z p q : ℕ} {a b c : Clocks}

theorem Pair.mono (h : Pair x y) : x≤y := by cases h <;> omega

theorem Pair.trans (h : Pair x y) (g : Pair y z) : Pair x z := by
  rcases h.disjoint g with rfl|rfl
  · exact g
  · exact h

private theorem extend (h : Shows shortcut x y a) (t : ℕ) :
    (shortcut^[a.1+t]) x=(shortcut^[a.2+t]) y := by
  unfold Shows at h
  rw [Nat.add_comm a.1,Nat.add_comm a.2,Function.iterate_add_apply]
  conv_rhs => rw [Function.iterate_add_apply]
  rw [h]

theorem Chain.compare (h : Chain sites x y a) (t : ℕ) :
    Pair ((shortcut^[a.1+t]) x) ((shortcut^[a.2+t]) y) := by
  induction h generalizing t with
  | move eq =>
    rw [extend eq t]
    exact .same _
  | turn _ hp => exact along hp _
  | @connect x y z a b _ _ ih jh =>
    have left := ih (b.1-a.2+t)
    have right := jh (a.2-b.1+t)
    rw [show a.2+(b.1-a.2+t)=b.1+(a.2-b.1+t) by omega] at left
    simp only [join,Nat.add_assoc]
    exact left.trans right

theorem Chain.values (h : Chain sites x y a) :
    let u := (shortcut^[a.1]) x
    let v := (shortcut^[a.2]) y
    v=u ∨ v=3*u+1 ∨ v=3*u+2 := by
  have r : Pair ((shortcut^[a.1]) x) ((shortcut^[a.2]) y) := h.compare 0
  dsimp only
  generalize (shortcut^[a.1]) x=u, (shortcut^[a.2]) y=v at *
  cases r <;> simp

/-- Separate the earlier and later positions by a chain of total b.
Keeping only p gives the prefix to p and the suffix from 3p+2.
Keeping only q gives a prefix all the way to q. Already these three
equalities force a direct meeting, without using the suffix from 3q+2. -/
theorem two_imply_none (live : Live p) (between : Chain sites (3*p+2) q b)
    (to_p : Shows shortcut x p a) (from_p : Shows shortcut (3*p+2) z (join b c))
    (to_q : Shows shortcut x q (join a b)) :
    Shows shortcut x z (join a (join b c)) := by
  let t := a.2+(b.1-a.2)
  have left : (shortcut^[(join a b).1]) x=(shortcut^[t]) p :=
    extend to_p (b.1-a.2)
  have middle : (shortcut^[t]) (3*p+2) ≤ (shortcut^[(join a b).2]) q := by
    rw [show t=b.1+(a.2-b.1) by unfold t;omega]
    exact (between.compare (a.2-b.1)).mono
  unfold Shows at to_q
  rw [←to_q,left] at middle
  have aligned : Shows shortcut x (3*p+2) ((join a b).1,t) :=
    left.trans (le_antisymm (along live t).mono middle)
  have clocks : join ((join a b).1,t) (join b c)=join a (join b c) := by
    simp only [join,t,Prod.mk.injEq]
    omega
  rw [←clocks]
  exact aligned.joined from_p

end CollatzMarks.Phase
