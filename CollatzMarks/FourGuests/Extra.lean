import CollatzMarks.FourGuests.Starts

/-! An extra odd move can pay for a new visitor. Its entire
prefix must be the two ordinary steps into n−2. -/
namespace CollatzMarks.FourGuests
open Mirror Reverse
variable {n k u v p j i a : ℕ}

private theorem none (zero : oddMoves p j=0) :
    (collatzStep^[j]) p≤p ∧ (j≠0 → 2*(collatzStep^[j]) p≤p) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [oddMoves,oddUpdate] at zero
    split at zero
    · rename_i even
      have := (ih (by omega)).1
      rw [Function.iterate_succ_apply',collatzStep,if_pos (Nat.even_iff.mpr even)]
      omega
    omega

private theorem one (cheap : oddMoves p j≤1) :
    (collatzStep^[j]) p≤3*p+1 ∧ (j≠1 → 2*(collatzStep^[j]) p≤3*p+2) := by
  induction j with
  | zero => rw [Function.iterate_zero_apply];omega
  | succ j ih =>
    rw [oddMoves,oddUpdate] at cheap
    rw [Function.iterate_succ_apply',collatzStep]
    split at cheap
    · rename_i even
      have := (ih (by omega)).1
      rw [if_pos (Nat.even_iff.mpr even)];omega
    rename_i odd
    obtain ⟨le,lt⟩ := none (by omega : oddMoves p j=0)
    rw [if_neg (mt Nat.even_iff.mp odd)]
    omega

private theorem cap (paid : oddMoves p j=1) (par : ((collatzStep^[j]) p)%2=1) :
    2*(collatzStep^[j]) p≤3*p+1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (show j≠0 by intro e;rw [e,oddMoves] at paid;contradiction)
  change oddMoves p (t+1)=1 at paid
  obtain ⟨hit,bill⟩ := Spare.previous par (rfl : (collatzStep^[t+1]) p=_)
  rw [←hit]
  exact (one (by omega : oddMoves p t≤1)).1

theorem only_prefix (large : 1000<n) (odd : n%2=1) (paid : oddMoves p j=1) (low : p<n)
    (hit : (collatzStep^[j]) p+2=n) : j=2 ∧ 3*p+5=2*n := by
  have jpos : j≠0 := by intro e;rw [e,oddMoves] at paid;contradiction
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jpos
  change oddMoves p (t+1)=1 at paid
  change (collatzStep^[t+1]) p+2=n at hit
  have h : ((collatzStep^[t+1]) p)%2=1 → t=1 ∧ 3*p+5=2*n := by
    intro par
    obtain ⟨go,bill⟩ := Spare.previous par (rfl : (collatzStep^[t+1]) p=_)
    have tight := (one (by omega : oddMoves p t≤1)).2
    have eq : t=1 := by omega
    subst t
    rw [Function.iterate_one,collatzStep] at go
    split at go <;> omega
  have par : ((collatzStep^[t+1]) p)%2=1 := by omega
  have := h par
  omega

def Entry (n k p j a d : ℕ) :=
  Route n k p j a ∨ (d=1 ∧ 3*p+5=2*n ∧ j=5*k+1 ∧ a=2*k+1)

theorem Row.required {d : ℕ} (c : Row n k u v) (lim : d≤1) (low : p<n)
    (hit : (collatzStep^[j]) p=16*v) (bill : oddMoves p j=a) (allowed : a≤2*k+d) :
    Entry n k p j a d := by
  by_cases cheap : a≤2*k
  · exact .inl (c.routes hit bill cheap (.inl low))
  have big := c.big
  obtain ⟨t,h,dur,par,fee⟩ := odd_suffix (by omega : 0<2*k) (by omega : 2*k≤oddMoves p j)
  rw [dur,oddMoves_add,fee] at bill
  have paid : oddMoves p t=1 := by omega
  have bound := cap paid par
  have tail : (collatzStep^[h]) ((collatzStep^[t]) p)=16*v := by
    rw [←Function.iterate_add_apply,Nat.add_comm,←dur,hit]
  have route := c.routes tail fee le_rfl (.inr ⟨rfl,by omega⟩)
  rcases route with ⟨b,_,_,_,_⟩|⟨near,last,_⟩
  · omega
  obtain ⟨le,eq⟩ := only_prefix c.large.1 (MinusFive.startOdd (by omega) c.source) paid low near
  exact .inr (by omega)

theorem Row.allow {d : ℕ} (c : Row n k u v) (r : Entry n k p j a d) :
    0<p ∧ p<n ∧ (collatzStep^[j]) p=16*v ∧ oddMoves p j=a ∧ a≤2*k+d := by
  rcases r with normal|⟨rfl,eq,len,fee⟩
  · obtain ⟨small,lo,go,count,cap⟩ := c.direct normal
    exact ⟨small,lo,go,count,by omega⟩
  have big := c.big
  have low := c.large.1
  obtain ⟨_,_,go,count,_⟩ := c.direct (p:=n-2) (j:=5*k-1) (a:=2*k) (.inr (by omega))
  have par : p%2=1 := by omega
  have start : (collatzStep^[2]) p=n-2 := by
    change collatzStep (collatzStep p)=_
    conv_lhs => arg 1;rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
    rw [show 3*p+1=2*(n-2) by omega]
    simp [collatzStep]
  have charge : oddMoves p 2=1 := by
    simp [oddMoves,oddUpdate,par,collatzStep,Nat.even_iff,show (3*p+1)%2=0 by omega]
  rw [show j=2+(5*k-1) by omega,oddMoves_add,start,count,charge,Nat.add_comm 2,
    Function.iterate_add_apply,start,go]
  omega

end CollatzMarks.FourGuests
