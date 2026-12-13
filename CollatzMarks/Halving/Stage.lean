import CollatzMarks.Second.Together

/-! Examine the free halving after the second climb. The visitor
is still compared with n. Its allowance counts only odd operations. -/
namespace CollatzMarks.Halving
open Entrance IntervalMap PairArrival Second ExitBudget Reverse
variable {n r s p d i : ℕ}

structure Stage (n r s : ℕ) : Prop where
  turn : Turn n r
  long : 2≤r
  live : 1≤s
  run : 2^s∣halfway n r+1
  stop : ¬2^(s+1)∣halfway n r+1

def time (r s : ℕ) := 2*r+1+2*s
def Extra (n r s d : ℕ) := ∃ p>0, p<n ∧ Seen p n d (time r s+1)
def Double (n r s : ℕ) := peak n r s%4=0
def base (n r : ℕ) := halfway n r/2
def branch (n r s : ℕ) := endValue (base n r) (s-1)
def goal (n r s : ℕ) := branch n r s/2

theorem Stage.param (h : Stage n r s) :
    ∃ u v, n+1=2^r*u ∧ u%2=1 ∧ 2^(s+1)*v=3^r*u+1 ∧ v%2=1 ∧
    halfway n r+1=2^s*v ∧ base n r+1=2^(s-1)*v ∧
    peak n r s+1=3^s*v ∧ branch n r s+1=3^(s-1)*v := by
  obtain ⟨u,first,odd,_⟩ := h.turn
  obtain ⟨v,next⟩ := h.run
  have par : v%2=1 := by
    by_contra no
    apply h.stop
    rw [next,pow_succ]
    exact Nat.mul_dvd_mul_left _ (by omega)
  have step := end_eq first
  obtain ⟨_,hp,left,_⟩ := sizes h.turn h.long
  have b : base n r+1=2^(s-1)*v := by
    have two : 2^s*v=2*(2^(s-1)*v) := by
      rw [←Nat.mul_assoc,←pow_succ',Nat.sub_add_cancel h.live]
    unfold base;omega
  exact ⟨u,v,first,odd,by rw [pow_succ',Nat.mul_assoc,←next];omega,
    par,next,b,end_eq next,end_eq b⟩

theorem Stage.pair (h : Stage n r s) :
    peak n r s=3*branch n r s+2 ∧ peak n r s%2=0 ∧ branch n r s%2=0 := by
  obtain ⟨_,v,_,_,_,odd,_,_,a,b⟩ := h.param
  have rel : 3^s*v=3*(3^(s-1)*v) := by
    rw [←Nat.mul_assoc,←pow_succ',Nat.sub_add_cancel h.live]
  have po := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=s-1)).mul (Nat.odd_iff.mpr odd))
  omega

theorem Stage.height (h : Stage n r s) :
    (collatzStep^[time r s]) n=peak n r s ∧ oddMoves n (time r s)=r+s ∧
    (collatzStep^[time r s+1]) n=peak n r s/2 ∧ oddMoves n (time r s+1)=r+s := by
  obtain ⟨u,first,odd,_⟩ := h.turn
  obtain ⟨go,fee⟩ := after first odd
  have atTop : (collatzStep^[time r s]) n=peak n r s := by
    rw [time,Nat.add_comm,Function.iterate_add_apply,go];rfl
  have price : oddMoves n (time r s)=r+s := by
    rw [time,oddMoves_add,fee,go];exact congrArg (r+·) (rise_count h.run)
  refine ⟨atTop,price,?_,?_⟩
  · rw [Function.iterate_succ_apply',atTop,collatzStep,if_pos (Nat.even_iff.mpr h.pair.2.1)]
  rw [oddMoves,price,atTop,oddUpdate,if_pos h.pair.2.1,add_zero]

theorem Stage.before (h : Stage n r s) :
    Later n r d ↔ Sender n (peak n r s) (r+s+d) := by
  obtain ⟨go,fee,_⟩ := h.height
  constructor
  · rintro ⟨k,live,starts,p,pos,small,seen⟩
    have le : k≤s := le_of_not_gt fun lt => h.stop ((pow_dvd_pow 2 lt).trans starts)
    have hit := seen.extend (by unfold time;omega : 2*r+1+2*k≤time r s)
    rw [at_last,go,fee] at hit
    exact ⟨p,pos,small,hit⟩
  rintro ⟨p,pos,small,yes⟩
  refine ⟨s,h.live,h.run,p,pos,small,?_⟩
  change Seen p n d (time r s)
  rwa [at_last,go,fee]

theorem Stage.after (h : Stage n r s) :
    Extra n r s d ↔ Sender n (peak n r s/2) (r+s+d) := by
  obtain ⟨_,_,go,fee⟩ := h.height
  simp only [Extra,Sender,at_last,go,fee]

theorem Stage.extend (h : Stage n r s) (yes : Later n r d) : Extra n r s d := by
  obtain ⟨p,pos,small,hit⟩ := h.before.mp yes
  have full : Seen p n d (time r s) := by rwa [at_last,h.height.1,h.height.2.1]
  exact ⟨p,pos,small,full.extend (by omega)⟩

end CollatzMarks.Halving
