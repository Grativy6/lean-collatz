import CollatzMarks.Fourth.Signal

/-! Three apparent branches of the fourth tick add no new answers.
A pointwise check on the ternary search trees removes all three. -/
namespace CollatzMarks.Fourth
open Across MovingCut

private def included : Tree → Tree → Bool
  | .none, _ => true
  | .all, t => match t with | .all => true | _ => false
  | .node a b c, t => included a (Tree.next t 0) && included b (Tree.next t 1) &&
      included c (Tree.next t 2)

private theorem sub {t u : Tree} (ok : included t u=true) (q : ℕ)
    (hit : t.read q=true) : u.read q=true := by
  induction t generalizing u q with
  | none => simp [Tree.read] at hit
  | all => cases u <;> simp [included,Tree.read] at ok ⊢
  | node a b c ha hb hc =>
    simp only [included,Bool.and_eq_true] at ok
    have shift : u.read q=(Tree.next u (q%3)).read (q/3) := by
      cases u with
      | node a b c => exact Tree.split a b c q
      | _ => rfl
    rw [shift]
    rw [Tree.read] at hit
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
    · rw [h]; exact ha ok.1.1 _ (by simpa [h] using hit)
    · rw [h]; exact hb ok.1.2 _ (by simpa [h] using hit)
    rw [h]; exact hc ok.2 _ (by simpa [h] using hit)

private def rest := (search 15 5 0 181).join
    ((search 13 7 0 725).join (search 13 7 0 739))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem absorbed : included rest root=true := by decide +kernel

theorem leaner (q : ℕ) :
    unionTree.read q = (firstTree.read q || (search 19 1 0 11).read q) := by
  change (firstTree.join ((search 19 1 0 11).join rest)).read q = _
  rw [Tree.both,Tree.both]
  by_cases h : rest.read q=true
  · have yes : firstTree.read q=true := by rw [firstTree,Tree.both,sub absorbed q h];rfl
    simp [yes]
  simp [show rest.read q=false by simpa using h]

theorem odd_iff (n : ℕ) (mark : n%12=5) (arm : n%8=1) :
    By n 4 ↔ By n 1 ∨ Reach 1 0 (2*n+1) := by
  let q := n/12
  have rep : 5+12*q=n := by unfold q;omega
  have x := union_iff q (by omega)
  rw [leaner,Bool.or_eq_true,start_iff,rep,sound (by decide : 1+19=20) (by decide : 0≤12),
    show value 1 11 q=2*n+1 by unfold value q;omega] at x
  exact x.symm

end CollatzMarks.Fourth
