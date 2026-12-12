import CollatzMarks.IntervalMap.Transfer

/-! Extend a meeting to the boundary of the clock square. All pairs
at one scale then use the very same two clocks. This gives a finite
test even when the candidate slopes range over all positive integers. -/
namespace CollatzMarks.IntervalMap
open Reverse

variable {F G : Finset ℕ} {A B h x y i j a b : ℕ}

theorem Edge.mono (ok : Edge A B h x y) {k : ℕ} (le : h≤k) : Edge A B k x y := by
  obtain ⟨u,lu,v,lv,meet,eq⟩ := ok
  refine ⟨u,by omega,v,by omega,meet,?_⟩
  unfold RateEq at *
  rw [show k+1-u=k-h+(h+1-u) by omega,show k+1-v=k-h+(h+1-v) by omega,pow_add,pow_add]
  simpa only [Nat.mul_assoc] using congrArg (2^(k-h)*·) eq

theorem Transfer.mono (ok : Transfer F G A B h) {k : ℕ} (le : h≤k) : Transfer F G A B k := by
  intro y hy
  obtain ⟨x,hx,edge⟩ := ok y hy
  exact ⟨x,hx,edge.mono le⟩

theorem Edge.boundary (ok : Edge A B h x y) :
    ∃ i≤h, ∃ j≤h, (i=h ∨ j=h) ∧ (collatzStep^[i]) x=(collatzStep^[j]) y ∧
      RateEq A B h i j (oddMoves x i) (oddMoves y j) := by
  obtain ⟨i,li,j,lj,hit,eq⟩ := ok
  let r := h-max i j
  refine ⟨i+r,by unfold r;omega,j+r,by unfold r;omega,by unfold r;omega,?_,?_⟩
  · rw [Nat.add_comm i,Nat.add_comm j,Function.iterate_add_apply,
      Function.iterate_add_apply collatzStep r j,hit]
  rw [oddMoves_add,oddMoves_add,hit]
  unfold RateEq at *
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r)
  rw [show h+1-i=r+(h+1-(i+r)) by unfold r;omega,
      show h+1-j=r+(h+1-(j+r)) by unfold r;omega,pow_add,pow_add] at eq
  rw [pow_add 6,pow_add 6]
  calc
    _ = (2^r*2^(h+1-(i+r))*6^(oddMoves x i)*A)*6^(oddMoves ((collatzStep^[j]) y) r) := by ring
    _ = _ := by rw [eq];ring

theorem RateEq.replace (rate : RateEq A B h i j a b) {u v : ℕ} (same : u+b=v+a) :
    RateEq A B h i j u v := by
  unfold RateEq at *
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<6^b)
  calc
    _ = 2^(h+1-i)*6^(u+b)*A := by rw [pow_add];ring
    _ = 2^(h+1-i)*6^a*A*6^v := by rw [same,pow_add];ring
    _ = _ := by rw [rate];ring

theorem at_limit (pos : 0<A) (li : i≤h) (lj : j≤h) (limit : i=h ∨ j=h)
    (rate : RateEq A B h i j a b) :
    Edge A B h x y ↔ (collatzStep^[i]) x=(collatzStep^[j]) y ∧ oddMoves x i+b=oddMoves y j+a := by
  constructor
  · intro ok
    obtain ⟨k,lk,l,ll,last,hit,eq⟩ := ok.boundary
    obtain ⟨time,moves⟩ := eq.diff rate pos lk ll li lj
    have e : k=i := by omega
    have f : l=j := by omega
    subst k;subst l
    exact ⟨hit,moves⟩
  rintro ⟨hit,moves⟩
  exact ⟨i,li,j,lj,hit,rate.replace moves⟩

theorem RateEq.drop (rate : RateEq A B h i j a b) (strict : B<A) :
    2^(h+1-i)*6^a < 2^(h+1-j)*6^b := by
  by_contra! bad
  have : 2^(h+1-j)*6^b*B < 2^(h+1-i)*6^a*A :=
    (Nat.mul_lt_mul_of_pos_left strict (by positivity : 0<2^(h+1-j)*6^b)).trans_le
      (Nat.mul_le_mul_right A bad)
  exact this.ne (Eq.symm rate)

end CollatzMarks.IntervalMap
