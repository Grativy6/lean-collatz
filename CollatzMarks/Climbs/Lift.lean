import CollatzMarks.Climbs.Exact

/-! A positive result only needs the congruence, the available
climb length and the two forward clocks. Completeness uses the
extra hypotheses in Ready. -/
namespace CollatzMarks.Climbs
open Reverse Entrance IntervalMap
variable {k n u H q s b c : ℕ}

theorem Site.guest (p : Site n k u H q) (small : s<3*k) :
    0<start u s ∧ start u s<n ∧ 2^(3*k-s)*(start u s+1)=n+5 := by
  have large := p.live.1
  have high := large.trans (Nat.le_mul_of_pos_left u (Nat.two_pow_pos s))
  have eq : 2^(3*k-s)*(start u s+1)=n+5 := by
    rw [initial (by omega),←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel small.le,p.src]
  have hi := p.hi
  have big := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 6≤3*k)
  have top := Nat.le_mul_of_pos_right (2^(3*k)) (by omega : 0<u)
  rw [←p.src] at top
  have cut := Nat.mul_le_mul_right (start u s+1)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤3*k-s))
  rw [eq] at cut
  have := initial (by omega : 0<u) s
  exact ⟨by omega,by omega,eq⟩

theorem Site.link (p : Site n k u H q) (odd : q%2=1) (ok : b∈choices H)
    (sum : s+b=2*k+3) :
    (collatzStep^[5*k+H+3]) n=(collatzStep^[s+(2*k+3)+H]) (start u s) ∧
    oddMoves (start u s) (s+(2*k+3)+H)=2*k+3 ∧ oddMoves n (5*k+H+3)=2*k+3 := by
  obtain ⟨go,paid⟩ := p.next odd
  obtain ⟨endpt,fee⟩ := (accepts_iff p.live.2 (by omega : (3*q+1)%6=4)
    p.slope sum).mp (member.mp ok).2
  have pos : 0<u := by have := p.live.1;omega
  obtain ⟨atTop,cost⟩ := climb pos (le_refl s)
  rw [Nat.sub_self,pow_zero,one_mul] at atTop
  have top : (collatzStep^[2*s]) (start u s)=3^s*u-1 := by omega
  rw [go,paid,show s+(2*k+3)+H=2*s+(H+b) by omega,oddMoves_add,top,cost,fee,
    Nat.add_comm (2*s),Function.iterate_add_apply,top,endpt,sum]
  exact ⟨rfl,rfl,rfl⟩

theorem Site.denies (p : Site n k u H q) (odd : q%2=1)
    (ok : b∈choices H) (lo : 3≤b) (hi : b≤2*k+3) : ¬Minimum n := by
  let s := 2*k+3-b
  have eq : s+b=2*k+3 := Nat.sub_add_cancel hi
  have min := p.hi
  obtain ⟨pos,lt,_⟩ := p.guest (s:=s) (by omega)
  exact fun bad => lt.not_ge (bad.floor pos ⟨_,_,(p.link odd ok eq).1⟩)

theorem Site.saving (p : Site n k u H q) (sum : s+b=2*k+3) (hi : 6≤k+b) :
    2^(k+b-3)*start u s<n := by
  have eq := (p.guest (s:=s) (by omega)).2.2
  rw [show 3*k-s=k+b-3 by omega,Nat.mul_succ] at eq
  have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤k+b-3)
  omega

/-- A direct way to specify this exit with low bits only. -/
def opens (k u H : ℕ) := 3^(2*k+2)*u ≡ 2^H+5 [MOD 2^(H+1)]

theorem open_iff (hi : 2≤k) (base : n+5=2^(3*k)*u) (depth : 7≤H) :
    opens k u H ↔ ∃ q, Site n k u H q ∧ q%2=1 := by
  constructor
  · intro eq
    have big := Nat.pow_le_pow_right (by decide : 0<2) depth
    have low : 2^H+5<2^(H+1) := by rw [pow_succ];omega
    have rem := (show _=(2^H+5)%_ from eq).trans (Nat.mod_eq_of_lt low)
    have bound := Nat.mod_le (3^(2*k+2)*u) (2^(H+1))
    rw [rem] at bound
    obtain ⟨m,h⟩ := (Nat.modEq_iff_exists_eq_add bound).mp (Nat.ModEq.symm eq)
    refine ⟨2*m+1,⟨hi,base,depth,?_⟩,by omega⟩
    rw [h,pow_succ];ring
  rintro ⟨q,p,odd⟩
  rw [opens,←p.line,show q=2*(q/2)+1 by omega,
    show 2^H*(2*(q/2)+1)+5=2^H+5+2^(H+1)*(q/2) by ring]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)

end CollatzMarks.Climbs
