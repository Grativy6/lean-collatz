import CollatzMarks.Mirror.FreshLink

/-! Use the unrestricted partner itself as a receipt for the marked
question at the very same original and the same first meeting. -/
namespace CollatzMarks.Mirror
open Reverse

def Wins (b : Bool) (r d s h w p : ℕ) : Prop :=
  p<w ∧ (b=true → p%12=5) ∧ fresh w p (2*r-1) (partnerClock b r d s h) ∧
    oddMoves p (partnerClock b r d s h)=r+d+s

variable {b : Bool} {r d s m h w u p q : ℕ}

theorem Wins.passage (win : Wins b r d s h w p) (P : Price b r d s h)
    (start : w+1=2^r*3^d*u) : Passage b r d s h u p :=
  (P.extract start win.1 win.2.1 win.2.2.1 win.2.2.2.le).2.2

theorem Price.wins_iff (P : Price b r d s h) (start : w+1=2^r*3^d*u) :
    AtMost b r w (r+d+s) ↔ ∃ p, Wins b r d s h w p := by
  constructor
  · rintro ⟨_,_,p,j,small,mark,first,cap⟩
    obtain ⟨rfl,paid,_⟩ := P.extract start small mark first cap
    exact ⟨p,small,mark,first,paid⟩
  rintro ⟨p,small,mark,first,paid⟩
  exact ⟨P.rise,⟨3^d*u,by rw [start,Nat.mul_assoc]⟩,p,_,small,mark,first,paid.le⟩

theorem Price.same_start (P : Price false r d s h) (Q : Price true r d m h)
    (start : w+1=2^r*3^d*u) :
    Wins true r d m h w p ↔ ∃ q, Link s m p q ∧ Wins false r d s h w q := by
  have run : 2^r∣w+1 := ⟨3^d*u,by rw [start,Nat.mul_assoc]⟩
  constructor
  · intro marked
    obtain ⟨q,link,pass⟩ := (marked.passage Q start).peel (P.gap Q)
    obtain ⟨_,below,rule,_,bill,_⟩ := P.connect start pass
    exact ⟨q,link,below,rule,(link.fresh_iff run marked.1 below).mp marked.2.2.1,bill⟩
  rintro ⟨q,link,any⟩
  obtain ⟨_,small,rule,_,bill,_⟩ := Q.connect start ((any.passage P start).prepend link)
  exact ⟨small,rule,(link.fresh_iff run small any.1).mpr any.2.2.1,bill⟩

/-- The absence of an unrestricted winner rules out a checkpoint
at its own minimum price. On a hit there is just one residue test. -/
theorem Price.checkpoint (P : Price false r d s h) (Q : Price true r d m h)
    (start : w+1=2^r*3^d*u) :
    AtMost true r w (r+d+m) ↔ ∃ q, Wins false r d s h w q ∧ Gate s m q := by
  rw [Q.wins_iff start]
  constructor
  · rintro ⟨p,win⟩
    obtain ⟨q,link,any⟩ := (P.same_start Q start).mp win
    exact ⟨q,any,gate_iff.mpr ⟨p,link⟩⟩
  rintro ⟨q,any,gate⟩
  obtain ⟨p,link⟩ := gate_iff.mp gate
  exact ⟨p,(P.same_start Q start).mpr ⟨q,link,any⟩⟩

/-- The full marked question is answered from the supplied unrestricted
winner, without checking for cycles or rerunning a search. -/
theorem Price.gate (P : Price false r d s h) (Q : Price true r d m h)
    (start : w+1=2^r*3^d*u) (any : Wins false r d s h w q) :
    AtMost true r w (r+d+m) ↔ Gate s m q := by
  rw [P.checkpoint Q start]
  refine ⟨?_,fun g => ⟨q,any,g⟩⟩
  rintro ⟨z,win,ok⟩
  rwa [P.unique (any.passage P start) (win.passage P start)]

/-- The extra gate always identifies a unit. On a hit this gives
the same convergence question on the strictly smaller partner. -/
theorem Wins.removes {m : ℕ} (win : Wins false r d s h w q) (gate : Gate s m q) :
    q%3≠0 ∧ ¬LeastUnitFailure w := by
  have unit : q%3≠0 := by unfold Gate at gate;omega
  exact ⟨unit,fun bad => bad.no_meeting win.1 unit ⟨_,_,win.2.2.1.1⟩⟩

end CollatzMarks.Mirror
