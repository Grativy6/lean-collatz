import CollatzMarks.Cluster.Inverse
import CollatzMarks.ReverseMinimum

/-! One unit of excess time above the two ordinary steps per group.
All clocks are the actual clocks of the original rule. -/
namespace CollatzMarks.Cluster.Repeated
open Reverse

def delay : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => index n + delay k (jump n)

def arrival (k n : ℕ) := (jump^[k]) n
def observed (k w s n : ℕ) := arrival k n=w ∧ delay k n=s

theorem ordinary (k n : ℕ) :
    (collatzStep^[2*k+delay k n]) n=arrival k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [delay,show 2*(k+1)+(index n+delay k (jump n))=
      2*k+delay k (jump n)+(index n+2) by omega,
      Function.iterate_add_apply,clock,ih,arrival,arrival,Function.iterate_succ_apply]

theorem extend {k w n s : ℕ} :
    observed (k+1) w s n ↔ ∃ j, j≤s ∧ index n=j ∧ observed k w (s-j) (jump n) := by
  simp only [observed,arrival,Function.iterate_succ_apply,delay]
  exact ⟨fun h ↦ ⟨_,by omega,rfl,h.1,by omega⟩,
    by rintro ⟨j,le,eq,e,c⟩;exact ⟨e,by omega⟩⟩

theorem at_zero (x y : ℕ) : jump x=y ∧ index x=0 ↔ x=4*y := by
  rw [ticket]
  norm_num

theorem at_one (x y : ℕ) : jump x=y ∧ index x=1 ↔ 3*x+2=4*y := by
  rw [ticket]
  norm_num
  omega

theorem none (k n w : ℕ) : observed k w 0 n ↔ n=4^k*w := by
  induction k generalizing n with
  | zero => simp [observed,arrival,delay]
  | succ k ih =>
    rw [extend,pow_succ',Nat.mul_assoc]
    constructor
    · rintro ⟨j,hj,i,h⟩
      have : j=0 := by omega
      rw [this] at i h
      exact (at_zero ..).mp ⟨(ih _).mp h,i⟩
    · intro e
      obtain ⟨a,b⟩ := (at_zero ..).mpr e
      exact ⟨0,le_rfl,b,(ih _).mpr a⟩

theorem one (k n w : ℕ) :
    observed k w 1 n ↔ ∃ a<k, 3*n+2*4^a=4^k*w := by
  induction k generalizing n with
  | zero => simp [observed,delay]
  | succ k ih =>
    rw [extend,pow_succ',Nat.mul_assoc]
    constructor
    · rintro ⟨j,hj,i,h⟩
      interval_cases j
      · obtain ⟨a,lt,e⟩ := (ih _).mp h
        have first := (at_zero n (jump n)).mp ⟨rfl,i⟩
        exact ⟨a+1,by omega,by rw [pow_succ'];omega⟩
      · have base := (none k _ _).mp h
        exact ⟨0,by omega,by simpa using (at_one ..).mp ⟨base,i⟩⟩
    · rintro ⟨a,lt,e⟩
      cases a with
      | zero =>
        obtain ⟨y,t⟩ := (at_one n (4^k*w)).mpr (by simpa using e)
        exact ⟨1,le_rfl,t,(none ..).mpr y⟩
      | succ a =>
        rw [pow_succ'] at e
        obtain ⟨y,t⟩ := (at_zero n (n/4)).mpr (by omega)
        exact ⟨0,by decide,t,(ih _).mpr ⟨a,by omega,by omega⟩⟩

private theorem first_steps {n : ℕ} (h : index n≤1) :
    oddMoves n (index n+2)=index n := by
  rcases show index n=0 ∨ index n=1 by omega with e|e
  · have eq := (at_zero n (jump n)).mp ⟨rfl,e⟩
    rw [e,eq]
    exact oddMoves_halves 2 _
  · have eq := (at_one n (jump n)).mp ⟨rfl,e⟩
    generalize jump n=w at eq
    rw [e]
    change oddMoves n 3=1
    have hn : n%2=0 := by omega
    have hm : n/2%2=1 := by omega
    have hf : (3*(n/2)+1)%2=0 := by omega
    simp [oddMoves,oddUpdate,collatzStep,Nat.even_iff,hn,hm,hf]

theorem cost {k n : ℕ} (cheap : delay k n≤1) :
    oddMoves n (2*k+delay k n)=delay k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [delay] at cheap ⊢
    rw [show 2*(k+1)+(index n+delay k (jump n))=
      (index n+2)+(2*k+delay k (jump n)) by omega,
      oddMoves_add,clock,first_steps (by omega),ih (by omega)]

theorem actual {k n w : ℕ} (h : observed k w 1 n) :
    (collatzStep^[2*k+1]) n=w ∧ oddMoves n (2*k+1)=1 := by
  rw [←h.2]
  exact ⟨(ordinary k n).trans h.1,cost h.2.le⟩

end CollatzMarks.Cluster.Repeated
