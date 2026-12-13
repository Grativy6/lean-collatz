import CollatzMarks.Beyond.Narrow

/-! The exceptional short second climb leaves the odd target
(3^r u − 11)/32. Its first odd predecessor is already too large
when r ≥ 10. Universal bounds handle long gaps in the reverse walk. -/
namespace CollatzMarks.Beyond
open Entrance Reverse
variable {x n r d u : ℕ}

theorem eleven (src : n+1=2^(r+1)*u) (high : 9≤r) (tag : n%3^d≤1)
    (odd : x%2=1) (eq : 2^5*x+11=3^(r+1)*u) : ¬Sender n x (d+(r+1)) := by
  have bound := size src (grown (by decide : 2^10*57≤3^10*1) (by omega : 10≤r+1))
  have large : n≤x := by omega
  rintro ⟨p,pos,lt,j,go,fee⟩
  obtain ⟨a,y,par,step,hit⟩ := back large odd lt go (d:=d+r) (by omega)
  by_cases tall : 5≤a
  · exact far src (by omega) tag step eq tall par (by decide) (by decide : 2*11+1≤3*8)
      (by decide) (rate (by decide : 3^8*8<4^8) (by omega)) ⟨p,pos,lt,hit⟩
  have rel : 3^(r+1)*u=3*(3^r*u) := by rw [pow_succ',Nat.mul_assoc]
  have possible : a=0 ∨ a=2 ∨ a=4 := by
    have := show a≤4 by omega
    interval_cases a <;> norm_num at step eq <;> omega
  rw [pow_succ,Nat.mul_assoc] at src
  rcases possible with rfl|rfl|rfl
  · have div := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : r≠0)) u
    exact no_three (by omega : 3∣y) (by omega) ⟨p,pos,lt,hit⟩
  · have next : 2^3*y+10=3^r*(2*u) := by rw [Nat.mul_left_comm (3^r)];omega
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
    exact ten src (by omega) tag par next ⟨p,pos,lt,hit⟩
  have next : 2^1*y+8=3^r*(2*u) := by rw [Nat.mul_left_comm (3^r)];omega
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
  exact eight src (by omega) tag par next (.inl rfl) ⟨p,pos,lt,hit⟩

end CollatzMarks.Beyond
