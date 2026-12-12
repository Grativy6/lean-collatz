import CollatzMarks.LongReturn.Connect

/-! Prescribe the binary length of the odd run and preserve the
terminal ternary class in the six-family search. -/
namespace CollatzMarks.LongReturn
open Mirror
open private shift_multiple from CollatzMarks.DeepAncestors

def advance (v e t : ℕ) := v+2^e*3^8*t

def Exact (v e : ℕ) := ∃ u, u%2=1 ∧ raised v+1=2^e*u

theorem Exact.divides {v e r : ℕ} (h : Exact v e) (le : r≤e) :
    2^r∣raised v+1 := by
  obtain ⟨u,_,eq⟩ := h
  rw [eq];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 le) _

theorem Exact.next {v e : ℕ} (h : Exact v e) : ¬2^(e+1)∣raised v+1 := by
  obtain ⟨u,odd,eq⟩ := h
  rw [eq,pow_succ]
  intro ge
  have := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) ge
  omega

theorem origin {e : ℕ} (two : 2≤e) :
    ∃ v, v%6561=1830 ∧ Exact v e := by
  let d := e-2
  let s := 2^d
  have cp := ((by decide : Nat.Coprime 3 2).pow_left 16).pow_right (d+1)
  obtain ⟨t,q,eq⟩ := shift_multiple cp (Nat.two_pow_pos _) (3^8*1830+5088+s)
  let v := 1830+3^8*t
  have pos : 0<q := by
    have nz : 0<2^(d+1)*q := by rw [←eq];positivity
    by_contra! bad
    simp [show q=0 by omega] at nz
  have fac : 3^8*v+5088=s*(2*q-1) := by
    apply Nat.add_right_cancel (m:=s)
    calc
      _ = 3^8*1830+5088+s+3^16*t := by unfold v;ring
      _ = s*(2*q) := by rw [eq,pow_succ,Nat.mul_assoc]
      _ = _ := by rw [←Nat.mul_succ,show (2*q-1).succ=2*q by omega]
  refine ⟨v,by unfold v;norm_num,2*q-1,by omega,?_⟩
  calc
    _ = 4*(3^8*v+5088) := by unfold raised;ring
    _ = 2^(d+2)*(2*q-1) := by rw [fac,pow_add];unfold s;ring
    _ = _ := by rw [show d+2=e by unfold d;omega]

theorem increment (v e t : ℕ) :
    raised (advance v e t)+1=raised v+1+2^e*(4*3^16*t) := by
  unfold raised advance
  ring

theorem Exact.shift {v e : ℕ} (h : Exact v e) (t : ℕ) :
    Exact (advance v e t) e := by
  obtain ⟨u,odd,eq⟩ := h
  refine ⟨u+4*3^16*t,by omega,?_⟩
  rw [increment,eq,Nat.mul_add]

theorem residue {v : ℕ} (h : v%6561=1830) (e t : ℕ) :
    (advance v e t)%6561=1830 := by
  have dv : 6561∣2^e*3^8*t := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  unfold advance;omega

theorem terminal {v : ℕ} (h : v%6561=1830) : start v%6561=6193 := by
  unfold start
  omega

theorem large {e : ℕ} (two : 2≤e) (bound : ℕ) :
    ∃ v, v%6561=1830 ∧ Exact v e ∧ bound≤start v := by
  obtain ⟨v,low,exact'⟩ := origin two
  have le := Nat.le_mul_of_pos_left bound (by positivity : 0<2^e*3^8)
  exact ⟨_,residue low e bound,exact'.shift bound,by unfold start advance;omega⟩

theorem shift_length {v e r : ℕ} (h : 2^r∣raised v+1) (le : r≤e) (t : ℕ) :
    2^r∣raised (advance v e t)+1 := by
  rw [increment];exact dvd_add h (dvd_mul_of_dvd_left (pow_dvd_pow 2 le) _)

theorem arrival {v e r : ℕ} (h : 2^r∣raised v+1) (le : r≤e) (t : ℕ) :
    4*atRise (advance v e t) r=4*atRise v r+3^(r+16)*(2^(e-r+4)*t) := by
  have a : 2^r*(atRise v r+1)=3^r*(raised v+1) := row h
  have b : 2^r*(atRise (advance v e t) r+1)=3^r*(raised (advance v e t)+1) :=
    row (shift_length h le t)
  rw [increment] at b
  have e' : 2^e=2^r*2^(e-r) := by rw [←pow_add,Nat.add_sub_of_le le]
  rw [e'] at b
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r)
  calc
    _ = 4*(2^r*(atRise (advance v e t) r+1))-4*2^r := by
      rw [Nat.mul_add,mul_one,Nat.mul_add,Nat.add_sub_cancel,Nat.mul_left_comm]
    _ = 4*(2^r*(atRise v r+1)+3^r*(2^r*2^(e-r)*(4*3^16*t)))-4*2^r := by
      rw [a,b,Nat.mul_add (3^r)]
    _ = _ := by
      rw [pow_add 3 r 16,pow_add 2 (e-r) 4]
      have eq : 4*(2^r*(atRise v r+1)+3^r*(2^r*2^(e-r)*(4*3^16*t)))=
          2^r*(4*atRise v r+3^r*3^16*(2^(e-r)*2^4*t))+4*2^r := by ring
      rw [eq,Nat.add_sub_cancel]

end CollatzMarks.LongReturn
