import CollatzMarks.Beyond.Deep

/-! Two small offsets remain before the unrestricted tail.
Keep the original cutoff as the binary scale changes. -/
namespace CollatzMarks.Beyond
open Halving Entrance Reverse
variable {x n r d u k : ℕ}

theorem size {C : ℕ} (src : n+1=2^r*u) (expand : 2^r*C≤3^r*1) :
    C*(n+1)≤3^r*u := by
  rw [src,Nat.mul_comm C (2^r*u),Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (by simpa using expand)

theorem back {y j : ℕ} (high : n≤y) (odd : y%2=1) (low : x<n)
    (hit : (collatzStep^[j]) x=y) (bill : oddMoves x j≤d+1) :
    ∃ a v, v%2=1 ∧ 3*v+1=2^(a+1)*y ∧ AtCost x v d := by
  obtain ⟨a,v,o,eq,go⟩ := last_odd high low hit bill
  cases a with
  | zero => rw [pow_zero,one_mul] at eq;omega
  | succ a => exact ⟨a,v,o,eq,go⟩

theorem eight (src : n+1=2^(r+1)*u) (high : 7≤r) (tag : n%3^d≤1)
    (odd : x%2=1) (eq : 2^k*x+8=3^(r+1)*u) (small : k=1 ∨ k=2) :
    ¬Sender n x (d+(r+1)) := by
  have bound := size src (grown (by decide : 2^8*24≤3^8*1) (by omega : 8≤r+1))
  have large : n≤x := by rcases small with rfl|rfl <;> norm_num at eq <;> omega
  rintro ⟨p,pos,lt,j,go,fee⟩
  obtain ⟨a,y,par,step,hit⟩ := back large odd lt go (d:=d+r) (by omega)
  by_cases tall : k≤a
  · exact far src high tag step eq tall par (by decide) (by decide : 2*8+1≤3*6)
      (by decide) (rate (by decide : 3^7*6<4^7) high) ⟨p,pos,lt,hit⟩
  have rel : 3^(r+1)*u=3*(3^r*u) := by rw [pow_succ',Nat.mul_assoc]
  have mult := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : r≠0)) u
  have correct : a+1=k := by
    rcases small with rfl|rfl
    · omega
    by_contra neq
    rw [show a=0 by omega] at step
    norm_num at step eq;omega
  rw [correct] at step
  exact no_three (by omega : 3∣y) (by omega) ⟨p,pos,lt,hit⟩

theorem ten (src : n+1=2^(r+1)*u) (high : 8≤r) (tag : n%3^d≤1)
    (odd : x%2=1) (eq : 2^3*x+10=3^(r+1)*u) :
    ¬Sender n x (d+(r+1)) := by
  have bound := size src (grown (by decide : 2^8*24≤3^8*1) (by omega : 8≤r+1))
  have large : n≤x := by omega
  rintro ⟨p,pos,lt,j,go,fee⟩
  obtain ⟨a,y,par,step,hit⟩ := back large odd lt go (d:=d+r) (by omega)
  by_cases tall : 3≤a
  · exact far src (by omega) tag step eq tall par (by decide) (by decide : 2*10+1≤3*8)
      (by decide) (rate (by decide : 3^8*8<4^8) high) ⟨p,pos,lt,hit⟩
  have rel : 3^(r+1)*u=3*(3^r*u) := by rw [pow_succ',Nat.mul_assoc]
  have fixed : a=1 := by
    have ha : a≤2 := by omega
    interval_cases a <;> norm_num at step eq <;> omega
  rw [fixed] at step
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
  rw [pow_succ,Nat.mul_assoc] at src
  have next : 2^2*y+8=3^(l+1)*(2*u) := by
    rw [Nat.mul_left_comm (3^(l+1))]
    change 3^(l.succ+1)*u=3*(3^(l+1)*u) at rel
    omega
  exact eight src (by omega) tag par next (.inr rfl) ⟨p,pos,lt,hit⟩

end CollatzMarks.Beyond
