import CollatzMarks.Spare.Routes

/-! A successful slope test gives a smaller visitor at any size.
At ten extra odd moves a converse already holds from 564 up. -/
namespace CollatzMarks.Spare
open Incoming Entrance IntervalMap PairArrival Thin Halving
open private envelope from CollatzMarks.Window
open private lift from CollatzMarks.NextCheckpoint.Grid
variable {n k r s d h c : ℕ}

theorem first_label (odd : k%2=1) (d h : ℕ) :
    found d h (k%3^d)=true ↔ Wins (shortcut k) (d+1) 3 2 h := by
  obtain ⟨a,eq⟩ := lift odd d
  exact semantics (by have := (turn odd).2.1;omega) eq

theorem wins_before (odd : n%2=1) (le : k≤n)
    (scale : 2*(shortcut n+1)=c*(k+1))
    (win : Wins (shortcut n) (d+1) c 2 h) : Before k n d := by
  obtain ⟨p,pos,t,_,hit,cap,gain⟩ := win
  have paid := (envelope t p).1
  rw [hit] at paid
  change 3^(odds t p)*(p+1)≤_ at paid
  refine (compress_before odd le).mpr ⟨p,pos,?_,t,hit,cap⟩
  have cmp : 2*3^(odds t p)*(p+1)<2*3^(odds t p)*(k+1) := calc
    _ ≤ 2*(2^t*(shortcut n+1)) := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left 2 paid
    _ = c*2^t*(k+1) := by rw [Nat.mul_left_comm,scale];ring
    _ < _ := Nat.mul_lt_mul_of_pos_right gain (Nat.succ_pos _)
  have := lt_of_mul_lt_mul_left' cmp
  omega

theorem sound_flag (q : Stage n r s) (yes : flags d h n=true) : Has n r d := by
  have odd : n%2=1 := by have := phase q.turn q.long;omega
  rw [flags,Bool.or_eq_true,first_label odd,PairArrival.price] at yes
  apply early q.turn q.long
  rw [quick_iff odd]
  rcases yes with a|b
  · exact .inl (wins_before odd le_rfl (by have := (turn odd).1;omega) a)
  exact .inr (wins_before (by omega) (by omega) (by rw [head];omega) b)

end CollatzMarks.Spare
