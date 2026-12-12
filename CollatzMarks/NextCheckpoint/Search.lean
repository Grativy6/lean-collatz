import CollatzMarks.IntervalMap.Trits
import CollatzMarks.Thin

/-! Exact semantics of the earlier ternary test. The finite computation
finds a reverse path precisely when the path improves the ratio of its
integer counters. It uses only the low trits of the target. -/
namespace CollatzMarks.Incoming
open IntervalMap Thin
open private odds_next from CollatzMarks.Thin

def Wins (x d c g h : ℕ) : Prop :=
  ∃ p>0, ∃ s≤h, (shortcut^[s]) p=x ∧ odds s p≤d ∧ c*2^s<g*3^(odds s p)

variable {x p c g d h s z a : ℕ}

private theorem win_base (pos : 0<x) (better : c<g) : Wins x d c g h :=
  ⟨x,pos,0,Nat.zero_le _,rfl,Nat.zero_le _,by simpa [odds,shortcutProfile] using better⟩

private theorem even_in (ok : Wins (2*x) d (2*c) g h) : Wins x d c g (h+1) := by
  obtain ⟨p,positive,s,le,hit,cost,win⟩ := ok
  have next : odds (s+1) p=odds s p := by rw [odds_next,hit];simp [oddUpdate]
  refine ⟨p,positive,s+1,by omega,?_,by rw [next];exact cost,?_⟩
  · rw [Function.iterate_succ_apply',hit];simp [shortcut]
  rwa [next,pow_succ',←Nat.mul_assoc,Nat.mul_comm c 2]

private theorem odd_in (step : x%3=2) (ok : Wins ((2*x-1)/3) d (2*c) (3*g) h) :
    Wins x (d+1) c g (h+1) := by
  obtain ⟨p,positive,s,le,hit,cost,win⟩ := ok
  have par : ((2*x-1)/3)%2≠0 := by omega
  have next : odds (s+1) p=odds s p+1 := by rw [odds_next,hit,oddUpdate,if_neg par]
  refine ⟨p,positive,s+1,by omega,?_,by omega,?_⟩
  · rw [Function.iterate_succ_apply',hit,shortcut,if_neg par];omega
  rwa [next,pow_succ',pow_succ' 3,←Nat.mul_assoc,←Nat.mul_assoc g,Nat.mul_comm c 2,Nat.mul_comm g 3]

private theorem decode (pos : 0<x) (label : x=z+3^d*a)
    (pass : smaller z d c g h=true) : Wins x d c g h := by
  induction h generalizing x z d a c g with
  | zero =>
    rw [smaller,decide_eq_true_eq] at pass
    exact win_base pos pass
  | succ h ih =>
    simp only [smaller,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      bne_iff_ne,beq_iff_eq] at pass
    rcases pass with better | ⟨more,⟨r,found⟩|found⟩
    · exact win_base pos better
    · obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero more
      rw [pow_succ',Nat.mul_assoc] at label
      have step : x%3=2 := by omega
      have lift : (2*x-1)/3=(2*z-1)/3+3^e*(2*a) := by rw [Nat.mul_left_comm];omega
      exact odd_in step (ih (by omega) lift found)
    exact even_in (ih (by omega) (show 2*x=2*z+3^d*(2*a) by rw [label];ring) found)

private theorem encode (label : x=z+3^d*a)
    (le : s≤h) (hit : (shortcut^[s]) p=x) (cost : odds s p≤d)
    (win : c*2^s<g*3^(odds s p)) : smaller z d c g h=true := by
  induction s generalizing h x z d a c g with
  | zero =>
    have low : c<g := by simpa [odds,shortcutProfile] using win
    cases h <;> simp [smaller,low]
  | succ s ih =>
    cases h with
    | zero => omega
    | succ h =>
      have paid : 0<d ∨ c<g := by
        by_cases zero : d=0
        · rw [show odds (s+1) p=0 by omega,pow_zero,mul_one] at win
          exact .inr ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans_lt win)
        omega
      rw [smaller,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true]
      rcases paid with pos|low
      · right
        refine ⟨pos.ne',?_⟩
        obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
        rw [Function.iterate_succ_apply',shortcut] at hit
        rw [odds_next,oddUpdate] at cost win
        by_cases even : (shortcut^[s]) p%2=0
        · rw [if_pos even] at hit cost win
          rw [Nat.add_zero,pow_succ',←Nat.mul_assoc,Nat.mul_comm c 2] at win
          exact .inr (ih (by rw [label];ring : 2*x=2*z+3^e.succ*(2*a))
            (by omega) (by omega) (by omega) win)
        rw [if_neg even] at hit cost win
        rw [pow_succ',pow_succ' 3,←Nat.mul_assoc,←Nat.mul_assoc g,
          Nat.mul_comm c 2,Nat.mul_comm g 3] at win
        rw [pow_succ',Nat.mul_assoc] at label
        have lift : (2*x-1)/3=(2*z-1)/3+3^e*(2*a) := by rw [Nat.mul_left_comm];omega
        left
        rw [Bool.and_eq_true,beq_iff_eq]
        exact ⟨by omega,ih lift (by omega) (by omega) (by omega) win⟩
      exact .inl (decide_eq_true low)

theorem semantics (pos : 0<x) (label : x=z+3^d*a) :
    smaller z d c g h=true ↔ Wins x d c g h := by
  refine ⟨decode pos label,?_⟩
  rintro ⟨p,_,s,le,hit,cost,win⟩
  exact encode label le hit cost win

end CollatzMarks.Incoming
