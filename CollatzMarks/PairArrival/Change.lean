import CollatzMarks.PairArrival.Exception

/-! Compare the two sides of the same meeting under zero and one
additional odd operation. The marking requirement changes the answer. -/
namespace CollatzMarks.PairArrival
open IntervalMap ExitBudget Reverse

variable {k r p n H q : ℕ}

theorem incoming (res : k%3=2) (high : 2<k) :
    ∃ p>0, p<k ∧ 3*p+1=2*k ∧ collatzStep p=2*k ∧ oddMoves p 1=1 := by
  let p := (2*k-1)/3
  have eq : 3*p+1=2*k := by unfold p;omega
  have odd : p%2≠0 := by omega
  refine ⟨p,by omega,by omega,eq,?_,?_⟩
  · rwa [collatzStep,if_neg (by rwa [Nat.even_iff])]
  simp [oddMoves,oddUpdate,odd]

theorem right_top (turn : Turn k r) (res : k%3=2) :
    Guard k (r+1+1) (endValue (2*k+1) (r+1)) := by
  obtain ⟨u,start,_,_⟩ := turn
  have rise : 2^(r+1)∣2*k+1+1 := ⟨u,by rw [pow_succ',Nat.mul_assoc,←start];omega⟩
  intro p j hit cap
  by_contra! small
  have digit : (2*k+1)%3=2 := by rw [Nat.add_mod,Nat.mul_mod,res]
  have eq := entry_only (by omega) rise digit (by omega) (by omega) hit cap
  omega

theorem only_sender (turn : Turn k r) (long : 2≤r) (res : k%3=2)
    (high : 2<k) (other : 3*p+1≠2*k) : Stops k (r+1+1) (joint k r) p := by
  obtain ⟨size,odd,left,right⟩ := sizes turn long
  have cap := right_top turn res p
  rw [right] at cap
  apply Stops.join _ cap size
  apply Stops.halve _ size (.inl odd)
  rw [←left]
  obtain ⟨u,start,_,_⟩ := turn
  intro j hit fee
  exact le_of_not_gt fun small =>
    other (entry_only (by omega) ⟨u,start⟩ res high small hit fee)

/-- On the left the incoming sender takes one odd step into the start.
On the right the earliest possible arrival is the joint itself. -/
theorem split (turn : Turn k r) (long : 2≤r) (res : k%3=2) (high : 2<k) (H : ℕ) :
    Offer k (2*k) 1 H (fun p => 0<p) ∧
      (Offer k (2*k+1) 1 H (fun p => 0<p) ↔ 2*r+3≤H) := by
  obtain ⟨p,pos,low,_,hit,fee⟩ := incoming res high
  refine ⟨⟨0,Nat.zero_le _,p,low,pos,1,hit,by rw [fee];omega⟩,?_⟩
  constructor
  · rintro ⟨i,le,x,small,_,j,go,cost⟩
    by_contra! early
    have stop : Protected k (2*k+1) (2*(r+1)) 1 := by
      apply Guard.earlier
      have protectedTop := right_top turn res
      obtain ⟨u,start,_,_⟩ := turn
      have rise : 2^(r+1)∣2*k+1+1 := ⟨u,by rw [pow_succ',Nat.mul_assoc,←start];omega⟩
      rw [rise_count rise]
      exact protectedTop
    exact small.not_ge (stop i (by omega) x j go.symm cost)
  intro le
  obtain ⟨a,ca⟩ := pair_path turn long (.inl rfl)
  obtain ⟨b,cb⟩ := pair_path turn long (.inr rfl)
  refine ⟨2*r+3,le,p,low,pos,1+(2*r+3),?_,?_⟩
  · rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_one,hit,a,b]
  rw [oddMoves_add,Function.iterate_one,hit,ca,cb,fee,Nat.add_comm]

theorem marked_stable (side : Side q n) :
    Offer (base q) n 1 H (fun p => p%12=5) ↔ 12≤H := by
  by_cases low : base q%3^1≤1
  · exact first_marked side low
  have res : base q%3=2 := by norm_num at low;omega
  apply marked_from side
  intro p hp
  have safe := only_sender (turn_three q) (by decide) res
    (by unfold base;omega) (p:=p) (by unfold base;omega)
  rw [meeting,show 8*mark q=2*(4*mark q) by ring] at safe
  exact safe.halve (by unfold base mark;omega) (.inr (by unfold mark;omega))

/-- This decoder reads just the side and q mod 3. -/
def time (q : ℕ) (right : Bool) := if q%3=2 then (if right then 9 else 0) else 11

def start (q : ℕ) (right : Bool) := if right then 2*base q+1 else 2*base q

theorem side (q : ℕ) (right : Bool) : Side q (start q right) := by
  cases right <;> simp [Side,start]

theorem one_move (q : ℕ) (right : Bool) (H : ℕ) :
    Offer (base q) (start q right) 1 H (fun p => 0<p) ↔ time q right≤H := by
  rw [time]
  split
  · rename_i special
    have rule := split (turn_three q) (by decide) (by unfold base;omega)
      (by unfold base;omega) H
    cases right
    · exact iff_of_true rule.1 (Nat.zero_le _)
    exact rule.2
  exact first_any (side q right) (by norm_num [base];omega)

end CollatzMarks.PairArrival
