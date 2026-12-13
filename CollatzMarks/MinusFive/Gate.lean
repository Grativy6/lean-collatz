import CollatzMarks.MinusFive.Ladder

/-! The new odd predecessor at the last tick grows by a factor
9/8 per repeat. Its entire incoming tree matters once it grows
too tall to be a smaller start itself. -/
namespace CollatzMarks.MinusFive
open Beyond Reverse Entrance IntervalMap
variable {n u k d v y : ℕ}

theorem parent (pos : 0<k) (src : n+5=2^(3*k)*u) (odd : u%2=1) :
    ∃ v, v%2=1 ∧ v+2=3^(2*k-1)*u ∧ (collatzStep^[5*k]) n=3*v+1 := by
  have go := (endpt pos src).1
  have eq : 3^(2*k)=3*3^(2*k-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  have par := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=2*k-1)).mul (Nat.odd_iff.mpr odd))
  rw [eq,Nat.mul_assoc] at go
  exact ⟨3^(2*k-1)*u-2,by omega,by omega,by omega⟩

theorem small (pos : 0<k) (src : n+5=2^(3*k)*u) (early : k≤9)
    (eq : v+2=3^(2*k-1)*u) : v<n := by
  have rate : 3^(2*k-1)+4≤2^(3*k) := by
    clear * - pos early
    interval_cases k <;> decide +kernel
  have live : 0<u := by by_contra! no;rw [show u=0 by omega,Nat.mul_zero] at src;omega
  have := Nat.mul_le_mul_right u rate
  rw [Nat.add_mul] at this
  omega

theorem late (src : n+5=2^(3*k)*u) (big : 10≤k) (eq : v+2=3^(2*k-1)*u) : n<v := by
  have rate : 2^(3*k)≤3^(2*k-1) := by
    clear * - big
    induction k,big using Nat.le_induction with
    | base => decide +kernel
    | succ k _ ih =>
      rw [show 3*(k+1)=3*k+3 by omega,show 2*(k+1)-1=2*k-1+2 by omega,pow_add 2,pow_add 3]
      exact Nat.mul_le_mul ih (by decide)
  have := Nat.mul_le_mul_right u rate
  omega

theorem front (src : n+5=2^(3*k)*u) (big : 10≤k) (tag : n%3^d≤1)
    (par : v%2=1) (eq : v+2=3^(2*k-1)*u) : ¬Sender n v (2*k-1+d) := by
  have scaled : 2*v+4=3^(2*k-1)*(2*u) := by rw [Nat.mul_left_comm,←eq];ring
  have ok := guarded (.inr ⟨rfl,by omega,big⟩) (by omega) src (startOdd (by omega) src) tag scaled
  rintro ⟨p,hp,lt,t,hit,fee⟩
  cases t with
  | zero =>
    rw [Function.iterate_zero_apply] at hit
    have := late src big eq
    omega
  | succ j =>
    obtain ⟨go,paid⟩ := Spare.previous par hit
    exact ok ⟨p,hp,lt,j,go,by omega⟩

theorem closed (src : n+5=2^(3*k)*u) (big : 10≤k) (tag : n%3^d≤1) :
    Clear n d (5*k) := by
  have pos : 0<k := by omega
  have early := prior pos src tag
  obtain ⟨_,fee,prev⟩ := endpt pos src
  have cost := (point pos src).2
  have tall := high pos src
  rw [clear_iff,prev,cost] at early
  rw [clear_iff,fee]
  rintro ⟨p,hp,lt,t,go,paid⟩
  cases t with
  | zero => rw [Function.iterate_zero_apply] at go;omega
  | succ j =>
    rw [Function.iterate_succ_apply',collatzStep] at go
    rw [oddMoves,oddUpdate] at paid
    split at go
    · rename_i ev
      rw [Nat.even_iff] at ev
      exact early ⟨p,hp,lt,j,by omega,by omega⟩
    rename_i ne
    rw [Nat.even_iff] at ne
    rw [if_neg ne] at paid
    have side := (endpt pos src).1
    rw [show 3^(2*k)=3*3^(2*k-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)],Nat.mul_assoc] at side
    exact front src big tag (v:=(collatzStep^[j]) p) (by omega) (by omega)
      ⟨p,hp,lt,j,rfl,by omega⟩

theorem decision (pos : 0<k) (src : n+5=2^(3*k)*u) (tag : n%3^d≤1) :
    ¬Clear n d (5*k) ↔ k≤9 ∧ u%2=1 := by
  constructor
  · intro found
    refine ⟨le_of_not_gt (fun big => found (closed src big tag)),?_⟩
    by_contra no
    have early := prior pos src tag
    obtain ⟨go,fee,prev⟩ := endpt pos src
    have even := dvd_mul_of_dvd_right (show 2∣u by omega) (3^(2*k))
    rw [clear_iff,prev,(point pos src).2] at early
    apply found
    rw [clear_iff,fee]
    exact (direct_half rfl (high pos src).le (.inl (by omega))).not.mpr early
  rintro ⟨early,odd⟩
  obtain ⟨p,par,eq,arrive⟩ := parent pos src odd
  rw [clear_iff,(endpt pos src).2.1,arrive,not_not]
  refine ⟨p,by omega,small pos src early eq,1,?_,(Mirror.moves_le ..).trans (by omega)⟩
  rw [Function.iterate_one,collatzStep,if_neg (by rw [Nat.even_iff];omega)]

theorem least (bad : Minimum n) (pos : 0<k) (src : n+5=2^(3*k)*u) (odd : u%2=1) :
    10≤k := by
  by_contra! early
  obtain ⟨p,par,eq,arrive⟩ := parent pos src odd
  have hit : Meet n p := ⟨5*k,1,by
    rw [arrive,Function.iterate_one,collatzStep,if_neg (by rw [Nat.even_iff];omega)]⟩
  exact (small pos src (by omega) eq).not_ge (bad.floor (by omega) hit)

end CollatzMarks.MinusFive
