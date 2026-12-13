import CollatzMarks.ClockGap.Loop

/-! Inside a sufficiently long halving block, a reported alignment
is the first meeting with this particular visitor at the stated
allowance. The visitor clock has no time cap. -/
namespace CollatzMarks.ClockGap
open Side Entrance
open Reverse (oddMoves)
variable {r s k t d j : ℕ}

theorem terminal (pick : selected r k t) (le : s≤width r) :
    (collatzStep^[whenAt r s]) (home t)=2^(width r-s)*low r t := by
  have eq := (falling pick le).1.symm.trans (shape pick).1
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s)
  rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le le]
  exact eq

theorem first_for_pair (pick : selected r k t) (long : 3≤r) (pos : 0<s) (le : s<width r)
    (tag : locate r=some (r+s)) (lo : 6≤d)
    (room : 4*3^(8+r+d)<2^(8+r+d+(width r-s))) (h : ℕ) :
    Seen (visitor t) (home t) d h ↔ whenAt r s≤h := by
  have yes := (reports pick long pos le).mp tag
  have positive : 0<low r t := by have := (landing pick).2;omega
  have fee : oddMoves (home t) (whenAt r s)=8+r := (falling pick le.le).2
  constructor
  · exact incoming_lower yes (terminal pick le.le) positive room (by rw [fee]) lo
  intro bound
  exact ⟨_,bound,_,yes.1.1,yes.1.2.trans_le (Nat.add_le_add_left lo _)⟩

/-- Every earlier pair of ordinary times in the closed rectangle is distinct. -/
theorem first_in_box (pick : selected r k t) (long : 3≤r) (pos : 0<s) (le : s<width r)
    (tag : locate r=some (r+s))
    (room : 4*3^(8+r+6)<2^(8+r+6+(width r-s))) :
    Corner collatzStep (home t) (visitor t) (whenAt r s) (whenAt r s+15) := by
  have yes := (reports pick long pos le).mp tag
  have point := terminal pick le.le
  have arrive := yes.1.1.trans point
  have positive : 0<low r t := by have := (landing pick).2;omega
  have fee : oddMoves (home t) (whenAt r s)=8+r := (falling pick le.le).2
  have price := yes.1.2.trans (congrArg (·+6) fee)
  have mono {v u p : ℕ} (h : v≤u) : oddMoves p v≤oddMoves p u := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Reverse.oddMoves_add];omega
  have before (a : ℕ) (lt : a < whenAt r s) :
      (collatzStep^[a]) (home t) ≠ 2^(width r-s)*low r t := by
    intro hit
    have cost := (mono (p:=home t) lt.le).trans_eq fee
    exact lt.ne (once positive room hit point (by omega) (by omega))
  have other (a : ℕ) (lt : a < whenAt r s+15) :
      (collatzStep^[a]) (visitor t) ≠ 2^(width r-s)*low r t := by
    intro hit
    exact lt.ne (once positive room hit arrive ((mono lt.le).trans_eq price) price.le)
  intro a ha b hb
  constructor
  · intro hit
    have eq := aligned point arrive before other ha hb hit
    have lag : b=a+15 := by omega
    subst b
    have seen : Seen (visitor t) (home t) 6 a := by
      refine ⟨a,le_rfl,_,hit.symm,?_⟩
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le ha
      have sum := yes.1.2
      rw [hv,show a+v+15=a+15+v by omega,Reverse.oddMoves_add,
        Reverse.oddMoves_add (home t),hit] at sum
      omega
    have low := (first_for_pair pick long pos le tag le_rfl room a).mp seen
    omega
  rintro ⟨rfl,rfl⟩
  exact yes.1.1.symm

end CollatzMarks.ClockGap
