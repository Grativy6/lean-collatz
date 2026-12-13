import CollatzMarks.Halving.Cycle

/-! A smaller start with a stated clock and price. The prefix
of d odd operations pays for the width of the lifted path. -/
namespace CollatzMarks.Halving
open IntervalMap PairArrival Second Entrance ExitBudget Reverse
variable {n r s h d p : ℕ}

def visitor (n h d : ℕ) := 2^d*((seed n h+1)/3^d)-1

theorem launch (bound : 7≤n) (width : 2^d*2^(h+2)<3^d)
    (tag : 3^d∣seed n h+1) :
    0<visitor n h d ∧ visitor n h d<n ∧
    (collatzStep^[2*d]) (visitor n h d)=seed n h ∧
    oddMoves (visitor n h d) (2*d)=d := by
  let z := (seed n h+1)/3^d
  have eq : seed n h+1=3^d*z := (Nat.mul_div_cancel' tag).symm
  have pos : 0<z := Nat.pos_of_mul_pos_left (by omega : 0<3^d*z)
  have top := Nat.mul_lt_mul_of_pos_right width (by omega : 0<n+1)
  have le : seed n h+1≤2^(h+2)*(n+1) := by
    have := Nat.le_mul_of_pos_left (n+1) (Nat.two_pow_pos (h+2))
    unfold seed;omega
  have lt : 2^d*z<n+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^d)
    rw [Nat.mul_left_comm,←eq]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ le) (by rwa [←Nat.mul_assoc])
  have nz : d≠0 := by
    rintro rfl
    have := Nat.two_pow_pos (h+2)
    simp only [pow_zero,one_mul] at width;omega
  have two := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤d)).trans
    (Nat.le_mul_of_pos_right _ pos)
  change 0<2^d*z-1 ∧ 2^d*z-1<n ∧ _
  exact ⟨by omega,by omega,LongReturn.ones (by unfold visitor;change 2^d*z-1+1=_;omega) eq⟩

theorem Stage.access (q : Stage n r s) (length : r=2*h+1) (live : 2≤s)
    (width : 2^d*2^(h+2)<3^d) (tag : 3^d∣seed n h+1) :
    0<visitor n h d ∧ visitor n h d<n ∧
    (collatzStep^[2*d+5*h+6]) (visitor n h d)=4*endValue (base n r) 1 ∧
    oddMoves (visitor n h d) (2*d+5*h+6)=r+1+d := by
  obtain ⟨pos,lt,go,paid⟩ := launch q.pos width tag
  obtain ⟨meet,fee⟩ := q.spare length live
  rw [Nat.add_assoc,oddMoves_add,go,paid,fee,Nat.add_comm (2*d),
    Function.iterate_add_apply,go,meet]
  exact ⟨pos,lt,rfl,by omega⟩

theorem Stage.rescue (q : Stage n r s) (length : r=2*h+1) (live : 2≤s)
    (width : 2^d*2^(h+2)<3^d) (tag : 3^d∣seed n h+1) (both : Double n r s) :
    Extra n r s d := by
  by_cases small : r≤3
  · exact q.via both (q.small_base small)
  obtain ⟨pos,lt,go,fee⟩ := q.access length live width tag
  exact q.via both ((q.assess (by omega)).mpr
    ⟨1,by decide,live,_,pos,lt,_,go,fee.le⟩)

end CollatzMarks.Halving
