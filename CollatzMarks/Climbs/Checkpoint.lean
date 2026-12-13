import CollatzMarks.Climbs.Home

/-! Pick one of the paired exponents so that the odd start p
reads one modulo three. Its sibling 4p+1 then reads five modulo
twelve, and costs two more ticks to the same meeting. -/
namespace CollatzMarks.Climbs.Home
open Reverse
variable {n k H t s u q b p j : ℕ}

theorem sibling (odd : p%2=1) (live : 0<j) :
    (collatzStep^[j+2]) (4*p+1)=(collatzStep^[j]) p := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero live.ne'
  rw [show w.succ+2=w+3 by omega,Function.iterate_add_apply,three_steps_four_one,
    Function.iterate_succ_apply,collatzStep,if_neg (by rw [Nat.even_iff];omega)]

theorem checkpoint (g : Site (exit t) k u H q) (odd : q%2=1)
    (ok : b∈choices H) (sum : s+b=2*k+3)
    (short : 7+s≤3*k) (live : 0<s) (good : start u s%3=1) :
    let m := 4*start u s+1
    m<root t ∧ m%12=5 ∧
      (collatzStep^[19+(5*k+H+3)]) (root t)=(collatzStep^[s+(2*k+3)+H+2]) m := by
  have parity : start u s%2=1 := by
    have := initial (by have := g.live.1;omega : 0<u) s
    have div := dvd_mul_of_dvd_left (dvd_pow_self 2 live.ne') u
    omega
  have threshold : exit t+5<32*root t := by unfold exit root;omega
  have a := (g.guest (s:=s) (by omega)).2.2
  have low := Nat.mul_le_mul_right (start u s+1)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7≤3*k-s))
  rw [a] at low
  refine ⟨by omega,by omega,?_⟩
  rw [Nat.add_comm 19,Function.iterate_add_apply,nineteen,
    sibling parity (by omega), (g.link odd ok sum).1]

theorem pair (g : Site (exit t) k u H q) (odd : q%2=1)
    (left : b∈choices H) (right : b+1∈choices H)
    (low : 10≤k+b) (high : b≤2*k+1) :
    ∃ m<root t, m%12=5 ∧ Meet (root t) m := by
  have unit : u%3≠0 := by
    intro zero
    have div := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero zero) (2^(3*k))
    rw [←g.src,exit] at div;omega
  let s := 2*k+2-b
  have len : s+b=2*k+2 := by unfold s;omega
  have h := initial (by have := g.live.1;omega : 0<u) s
  have no : start u s%3≠2 := by
    intro bad
    have div : 3∣2^s*u := by rw [←h];omega
    exact unit (Nat.dvd_iff_mod_eq_zero.mp
      (((by decide : Nat.Coprime 3 2).pow_right s).dvd_of_dvd_mul_left div))
  by_cases good : start u s%3=1
  · obtain ⟨lt,rem,eq⟩ := checkpoint g odd right (s:=s) (by omega) (by omega) (by omega) good
    exact ⟨_,lt,rem,_,_,eq⟩
  have h' := initial (by have := g.live.1;omega : 0<u) (s+1)
  rw [pow_succ',Nat.mul_assoc] at h'
  obtain ⟨lt,rem,eq⟩ :=
    checkpoint g odd left (s:=s+1) (by omega) (by omega) (by omega) (by omega)
  exact ⟨_,lt,rem,_,_,eq⟩

theorem family (hi : 2≤k) (depth : 7≤H) (hit : test k H t)
    (left : b∈choices H) (right : b+1∈choices H)
    (low : 10≤k+b) (high : b≤2*k+1) :
    Refined.Candidate (root t) ∧ ∃ m<root t, m%12=5 ∧ Meet (root t) m := by
  obtain ⟨_,_,g,odd⟩ := (test_iff hi depth).mp hit
  exact ⟨candidate t,pair g odd left right low high⟩

end CollatzMarks.Climbs.Home
