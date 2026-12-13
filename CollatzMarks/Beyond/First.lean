import CollatzMarks.Beyond.Four

/-! One extra bit decides the last step of an arbitrarily
long window. In the yes case the visitor runs 29 fewer ticks
and uses eleven fewer odd moves. -/
namespace CollatzMarks.Beyond
open IntervalMap PairArrival Entrance ExitBudget Reverse
variable {n t x d : ℕ}

def firstTime (t : ℕ) := 12*t+5

theorem verdict (chain : Chain n (pairs (t+3)) x) (tag : n%3^d≤1)
    (rem : x%16=5) :
    ¬Clear n d (firstTime (t+3)) ↔ x%32=21 := by
  obtain ⟨final,price⟩ := original chain rem 4 (by decide)
  have large := (tall chain).1
  constructor
  · intro found
    by_contra miss
    have single : x%32=5 := by omega
    have atFour : (collatzStep^[12*(t+3)+4]) n=2*((3*x+1)/16) := by
      rw [show 12*(t+3)+4=12*(t+3)+1+3 by omega,(original chain rem 3 (by decide)).1]
      omega
    exact found ((even_next atFour (by omega) (.inl (by omega))).mpr (through_four chain tag rem))
  intro yes
  obtain ⟨pos,lt,hit,fee⟩ := catch_up chain yes
  rw [firstTime,clear_iff,not_not,show 12*(t+3)+5=12*(t+3)+1+4 by omega,final,price]
  exact ⟨_,pos,lt,_,hit,by omega⟩

theorem schedule (chain : Chain n (pairs (t+3)) x) (yes : x%32=21) :
    let p := partner n
    let k := firstTime (t+3)
    0<p ∧ p<n ∧ n<(collatzStep^[k]) n ∧
    (collatzStep^[k-29]) p=(collatzStep^[k]) n ∧
    oddMoves p (k-29)+11=oddMoves n k := by
  obtain ⟨pos,lt,hit,fee⟩ := catch_up chain yes
  obtain ⟨go,price⟩ := original chain (by omega) 4 (by decide)
  have large := (tall chain).1
  dsimp only
  rw [show firstTime (t+3)-29=12*t+12 by unfold firstTime;omega,
    show firstTime (t+3)=12*(t+3)+1+4 by unfold firstTime;omega,go,hit,fee,price]
  exact ⟨pos,lt,by omega,rfl,by omega⟩

theorem first_hit (chain : Chain n (pairs (t+3)) x) (tag : n%3^d≤1)
    (yes : x%32=21) (j : ℕ) : Clear n d j ↔ j<firstTime (t+3) := by
  constructor
  · intro clear
    by_contra! far
    exact (verdict chain tag (by omega)).mpr yes (clear.earlier far)
  intro small
  exact (through_four chain tag (by omega)).earlier (by unfold firstTime at small;omega)

theorem eliminates (chain : Chain n (pairs (t+3)) x) (yes : x%32=21) : ¬Minimum n := by
  obtain ⟨pos,lt,_,hit,_⟩ := schedule chain yes
  exact fun bad => lt.not_ge (bad.floor pos ⟨_,_,hit.symm⟩)

theorem no_drop (chain : Chain n (pairs (t+3)) x) (exit : x%16=5)
    {j : ℕ} (le : j≤firstTime (t+3)) : n≤(collatzStep^[j]) n := by
  have lim := (tall chain).1
  by_cases stop : j=firstTime (t+3)
  · rw [stop,show firstTime (t+3)=12*(t+3)+1+4 by unfold firstTime;omega,
      (original chain exit 4 (by decide)).1];omega
  have enough : j≤12*(t+3)+4 := by unfold firstTime at *;omega
  have clear := (through_four chain (d:=0) (by omega) exit).earlier enough
  by_contra! lt
  have live : 0<n := by have := chain.head;omega
  exact clear _ (iter_pos live j) lt (at_last.mpr ⟨0,rfl,Nat.zero_le _⟩)

end CollatzMarks.Beyond
