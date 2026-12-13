import CollatzMarks.Mixed.Recurring
import CollatzMarks.Mixed.JumpLimit

/-! The next complete binary row is an odd predecessor of the
previous one. Both of the earlier proposed senders also admit odd
predecessors. This gives a smaller meeting even though the
five-letter tests fail on the unsplit family. -/
namespace CollatzMarks.Quarter.Return
open Mixed
variable {x y z w : ℕ}

def line : Ray := ⟨524288,337919⟩
def start (q : ℕ) := 524288*q+337919
def left (q : ℕ) := 354294*q+228353
def right (q : ℕ) := 442368*q+285119

theorem previous (edge : 3*x+1=2*y) : (collatzStep^[2]) x=y := by
  change collatzStep (collatzStep x)=y
  have first : collatzStep x=2*y := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega),edge]
  rw [first]
  simp [collatzStep]

/-- Reverse one odd shortcut on each side of a meeting. -/
theorem transport (a : 3*x+1=2*y) (b : 3*z+1=2*w)
    (small : w<y) (hit : Meet y w) : 0<z ∧ z<x ∧ Meet x z := by
  have l : Meet x y := ⟨2,0,previous a⟩
  have r : Meet z w := ⟨2,0,previous b⟩
  exact ⟨by omega,by omega,l.trans (hit.trans r.symm)⟩

private theorem carried (t : ℕ) (a : 3*x+1=2*JumpFamily.start t)
    (b : 3*y+1=2*JumpFamily.left t) (c : 3*z+1=2*JumpFamily.right t) :
    Lower x := by
  have price := JumpFamily.smaller t
  have go : Meet (JumpFamily.start t) (JumpFamily.middle t) := ⟨30,0,JumpFamily.at_thirty t⟩
  have h := Jump.fork (JumpFamily.left t)
  rw [show 3*JumpFamily.left t+1=JumpFamily.middle t by
    unfold JumpFamily.left JumpFamily.middle;ring] at h
  rcases h with short|later
  · exact ⟨y,transport a b price.2.1 (go.trans short)⟩
  have endpt : Meet (JumpFamily.right t) (3*JumpFamily.middle t+1) :=
    ⟨23,0,JumpFamily.return_clock t⟩
  exact ⟨z,transport a c price.2.2.2 (go.trans (later.trans endpt.symm))⟩

theorem lower (q : ℕ) : Lower (start q) := by
  apply carried (3*q+1) (y:=left q) (z:=right q)
  · unfold start JumpFamily.start;ring
  · unfold left JumpFamily.left;ring
  · unfold right JumpFamily.right;ring

theorem via_quarter (q : ℕ) (par : q%2=0) :
    ∃ t : ℕ, (t=31 ∨ t=32) ∧
      (collatzStep^[t+2]) (start q)=(collatzStep^[t]) (start q/4) := by
  have eq : start q=origin 9 (256*q+165) := by unfold start origin;norm_num;omega
  obtain ⟨k,eqk⟩ : ∃ k, q=2*k := ⟨q/2,by omega⟩
  have chk : passes (3^9*(256*q+165))=true := by
    rw [passes,decide_eq_true_eq,eqk]
    left
    rw [show 3^9*(256*(2*k)+165)=512*(19683*k+6343)+79 by ring]
    simp [Nat.add_mod]
  rw [eq]
  exact (quarter (by omega) chk).2.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
theorem no_word : ¬∃ u, Jump.accepts line line u=true := by
  rw [←Uniform.Search.expanded_iff (by decide : 0<line.a)]
  decide +kernel

theorem no_minimum {n : ℕ} (fail : IntervalMap.Minimum n) : n%524288≠337919 := by
  intro key
  obtain ⟨p,pos,small,hit⟩ := lower (n/524288)
  have eq : start (n/524288)=n := by unfold start;rw [←key,Nat.div_add_mod]
  rw [eq] at small hit
  exact small.not_ge (fail.floor pos hit)

end CollatzMarks.Quarter.Return
