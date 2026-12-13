import CollatzMarks.MinusFive.Wall

/-! The negative orbit 5 → 14 → 7 → 20 → 10 → 5 records
magnitudes. Its first 5k−1 ticks lift unconditionally at this
address. The very last tick is an ordinary halving. -/
namespace CollatzMarks.MinusFive
open Beyond Mirror Reverse Entrance
variable {n u k d : ℕ}

theorem rhythm (pos : 0<k) :
    (minusStep^[5*k-1]) 5=10 ∧ count 5 (5*k-1)=2*k := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨step,pay⟩ := Halving.cycle h
  rw [show 5*(h+1)-1=5*h+2+1+1 by omega,Function.iterate_succ_apply',
    Function.iterate_succ_apply',end_count,end_count,step,pay,Function.iterate_succ_apply',step]
  norm_num [minusStep,oddUpdate]
  omega

theorem point (pos : 0<k) (src : n+5=2^(3*k)*u) :
    (collatzStep^[5*k-1]) n+10=3^(2*k)*(2*u) ∧ oddMoves n (5*k-1)=2*k := by
  obtain ⟨go,paid⟩ := rhythm pos
  have base : n+5=2^(5*k-1-count 5 (5*k-1))*(2*u) := by
    rw [src,paid,←Nat.mul_assoc,←pow_succ,show 5*k-1-2*k+1=3*k by omega]
  obtain ⟨same,fee⟩ := Mirror.realize (dvd_mul_right 2 _) base
  rw [go,paid] at same
  exact ⟨same,fee.trans paid⟩

theorem endpt (pos : 0<k) (src : n+5=2^(3*k)*u) :
    (collatzStep^[5*k]) n+5=3^(2*k)*u ∧ oddMoves n (5*k)=2*k ∧
      (collatzStep^[5*k-1]) n=2*(collatzStep^[5*k]) n := by
  obtain ⟨go,fee⟩ := point pos src
  rw [Nat.mul_left_comm] at go
  have next : (collatzStep^[5*k]) n=((collatzStep^[5*k-1]) n)/2 ∧ oddMoves n (5*k)=2*k := by
    have step : (collatzStep^[5*k-1+1]) n=((collatzStep^[5*k-1]) n)/2 ∧
        oddMoves n (5*k-1+1)=2*k := by
      rw [Function.iterate_succ_apply',collatzStep,if_pos (by rw [Nat.even_iff];omega),
        oddMoves,oddUpdate,if_pos (by omega),fee]
      simp
    rwa [Nat.sub_add_cancel (by omega : 1≤5*k)] at step
  omega

theorem high (pos : 0<k) (src : n+5=2^(3*k)*u) :
    n<(collatzStep^[5*k]) n := by
  have p : 0<u := by by_contra! no;rw [show u=0 by omega,Nat.mul_zero] at src;omega
  have grow : 2^(3*k)<3^(2*k) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_lt_pow_left (by decide) pos.ne'
  have := Nat.mul_lt_mul_of_pos_right grow p
  have := (endpt pos src).1
  omega

theorem startOdd (pos : 0<k) (src : n+5=2^(3*k)*u) : n%2=1 := by
  have div : 2∣n+5 := by rw [src];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  omega

theorem prior (pos : 0<k) (src : n+5=2^(3*k)*u) (tag : n%3^d≤1) :
    Clear n d (5*k-1) := by
  obtain ⟨go,fee⟩ := point pos src
  rw [clear_iff,fee]
  exact guarded (.inl ⟨by decide,by simp [allowed],cycleRate k⟩) (by omega) src (startOdd pos src) tag go

end CollatzMarks.MinusFive
