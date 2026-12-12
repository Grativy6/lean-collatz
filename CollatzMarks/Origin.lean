import CollatzMarks.UnitMinimum

/-! Recover a start and an odd run from the parameter after a single even.
Phase is a necessary residue test for a least failing unit. -/
namespace CollatzMarks.Origin
open RunPair
open private odd_end from CollatzMarks.RunPair

def phase (n : ℕ) := n%12=7 ∨ n%36=23

/-- r counts the odd inputs after the first two. -/
def Source (q n r : ℕ) : Prop :=
  phase n ∧ ∃ u, 4*q+3=3^r*u ∧ n+1=2^(r+2)*u

def peel (x : ℕ) : ℕ × ℕ :=
  if h : x%3=0 ∧ 0<x then
    let p := peel (x/3)
    (p.1+1,p.2)
  else (0,x)
termination_by x
decreasing_by omega

theorem peel_spec {x : ℕ} (pos : 0<x) :
    x=3^(peel x).1*(peel x).2 ∧ (peel x).2%3≠0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [peel]
    split
    next h =>
      obtain ⟨eq,unit⟩ := ih (x/3) (by omega) (by omega)
      dsimp only
      rw [pow_succ',Nat.mul_assoc,←eq]
      exact ⟨by omega,unit⟩
    next h =>
      simp
      omega

private theorem peel_pow {u : ℕ} (hu : u%3≠0) (r : ℕ) :
    peel (3^r*u)=(r,u) := by
  induction r with
  | zero => simp only [pow_zero,one_mul];rw [peel,dif_neg (by omega)]
  | succ r ih =>
    have pos := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=r)) (by omega : 0<u)
    rw [pow_succ',Nat.mul_assoc,peel,dif_pos (by omega)]
    simp only [Nat.mul_div_cancel_left _ (by decide : 0<3),ih]

private theorem coprime_unit {u : ℕ} (hu : u%3≠0) (r : ℕ) : (2^r*u)%3≠0 := by
  intro h
  have dv : 3 ∣ 2^r*u := Nat.dvd_of_mod_eq_zero h
  have co : Nat.Coprime 3 (2^r) := (by decide : Nat.Coprime 3 2).pow_right _
  exact hu (Nat.mod_eq_zero_of_dvd (co.dvd_of_dvd_mul_left dv))

def reconstruct (e u : ℕ) : Option (ℕ × ℕ) :=
  let c := 2^e*u
  if c%3=2 then some (4*c-1,e)
  else if e=0 then none
  else some (6*c-1,e-1)

def decode (q : ℕ) :=
  let p := peel (4*q+3)
  reconstruct p.1 p.2

theorem unique {q n r : ℕ} (h : Source q n r) : decode q=some (n,r) := by
  obtain ⟨ph,u,fac,start⟩ := h
  unfold phase at ph
  rw [pow_add,Nat.mul_comm (2^r),Nat.mul_assoc] at start
  norm_num at start
  by_cases unit : u%3≠0
  · have := coprime_unit unit r
    simp only [decode,fac,peel_pow unit,reconstruct]
    rw [if_pos (by omega)]
    congr 2
    omega
  · obtain ⟨v,rfl⟩ : ∃ v, u=3*v := ⟨u/3,by omega⟩
    have eq : n+1=6*(2^(r+1)*v) := by
      rw [start,pow_succ]
      ring
    have unit : v%3≠0 := by
      intro div
      obtain ⟨w,hw⟩ : ∃ w, v=3*w := ⟨v/3,by omega⟩
      rw [hw,Nat.mul_left_comm (2^(r+1))] at eq
      omega
    rw [←Nat.mul_assoc,←pow_succ] at fac
    simp only [decode,fac,peel_pow unit,reconstruct]
    rw [if_neg (by omega),if_neg (by omega)]
    congr 2
    omega

private theorem recover {e u q : ℕ} (fac : 4*q+3=3^e*u) (unit : u%3≠0) {n r : ℕ}
    (out : reconstruct e u=some (n,r)) : Source q n r := by
  have nz := coprime_unit unit e
  unfold reconstruct at out
  dsimp only at out
  split at out
  next c =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj out)
    refine ⟨Or.inl (by omega),u,fac,?_⟩
    rw [show 2^(e+2)*u=4*(2^e*u) by ring]
    omega
  next c =>
    split at out
    · contradiction
    next pos =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj out)
      obtain ⟨d,rfl⟩ : ∃ d, e=d+1 := ⟨e-1,by omega⟩
      have even : 2^(d+1)*u=2*(2^d*u) := by rw [pow_succ',Nat.mul_assoc]
      refine ⟨Or.inr (by omega),3*u,?_,?_⟩
      · rw [fac,pow_succ,Nat.mul_assoc,Nat.add_sub_cancel]
      · rw [Nat.add_sub_cancel,Nat.sub_add_cancel (by omega)]
        ring

theorem exact_source (q n r : ℕ) : decode q=some (n,r) ↔ Source q n r := by
  obtain ⟨fac,unit⟩ := peel_spec (x:=4*q+3) (by omega)
  exact ⟨recover fac unit,unique⟩

theorem no_source (q : ℕ) : decode q=none ↔ q%3=1 := by
  obtain ⟨fac,unit⟩ := peel_spec (x:=4*q+3) (by omega)
  unfold decode reconstruct
  dsimp only
  generalize he : (peel (4*q+3)).1=e at *
  generalize hv : (peel (4*q+3)).2=v at *
  cases e with
  | zero =>
    simp only [pow_zero,one_mul] at fac ⊢
    split <;> simp <;> omega
  | succ e =>
    rw [pow_succ',Nat.mul_assoc] at fac
    split <;> simp <;> omega

private theorem growth {n t : ℕ} (h : Rising n t) :
    2^t*((shortcut^[t]) n + 1)=3^t*(n+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have odd := h t (by omega)
    have step : 2*(shortcut ((shortcut^[t]) n)+1)=3*((shortcut^[t]) n+1) := by
      simp [shortcut,odd]
      omega
    rw [Function.iterate_succ_apply',pow_succ 2,pow_succ' 3,Nat.mul_assoc,step,
      Nat.mul_left_comm,ih (fun i hi => h i (by omega)),Nat.mul_assoc]

theorem source_iff {n q r : ℕ} : Source q n r ↔
    phase n ∧ Rising n (r+2) ∧ (shortcut^[r+2]) n=36*q+26 := by
  constructor
  · rintro ⟨ph,u,e,f⟩
    have hu : u%2=1 := by
      by_contra ne
      obtain ⟨m,hm⟩ : ∃ m, u=2*m := ⟨u/2,by omega⟩
      rw [hm,Nat.mul_left_comm] at e
      omega
    have rise := (odd_end hu f).1
    refine ⟨ph,rise,?_⟩
    have hi := growth rise
    have e1 : 2^(r+2)*((shortcut^[r+2]) n+1)=2^(r+2)*(9*(4*q+3)) := by
      rw [hi,e,f,pow_add 3];ring
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) e1
    omega
  · rintro ⟨ph,rise,last⟩
    have hi := growth rise
    rw [last,show 36*q+26+1=9*(4*q+3) by omega,pow_add 3] at hi
    have e : 2^(r+2)*(4*q+3)=3^r*(n+1) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(9:ℕ))
      convert hi using 1 <;> ring
    have co : Nat.Coprime (3^r) (2^(r+2)) :=
      ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
    obtain ⟨u,fac⟩ := co.dvd_of_dvd_mul_left
      (show 3^r ∣ 2^(r+2)*(4*q+3) from ⟨n+1,e⟩)
    rw [fac,Nat.mul_left_comm] at e
    exact ⟨ph,u,fac,Nat.eq_of_mul_eq_mul_left (by positivity) e.symm⟩

/-- An exact replay of both legs, even for a source that converges. -/
theorem replay {n q r : ℕ} (h : decode q=some (n,r)) :
    phase n ∧ Rising n (r+2) ∧ (shortcut^[r+2]) n=36*q+26 ∧
    (shortcut^[r+3]) n=18*q+13 ∧ (shortcut^[r+2]) (partner n)=3*q+2 := by
  obtain ⟨ph,rise,endpt⟩ := source_iff.mp ((exact_source _ _ _).mp h)
  have res : n%4=3 := by unfold phase at ph;omega
  obtain ⟨a,left,right⟩ := one_even res rise (by omega)
  have step : shortcut ((shortcut^[r+2]) n)=18*a+13 := by
    rw [←left,Function.iterate_succ_apply' shortcut (r+2)]
  rw [shortcut,if_pos (by omega)] at step
  obtain rfl : a=q := by omega
  exact ⟨ph,rise,endpt,left,right⟩

theorem recovers_failure {n r q : ℕ} (fail : LeastUnitFailure n) (up : Rising n (r+2))
    (even : (shortcut^[r+2]) n%2=0) (left : (shortcut^[r+3]) n=18*q+13) :
    decode q=some (n,r) := by
  have step : shortcut ((shortcut^[r+2]) n)=18*q+13 := by
    rw [←left,Function.iterate_succ_apply' shortcut (r+2)]
  rw [shortcut,if_pos even] at step
  exact unique (source_iff.mpr ⟨fail.phases,up,by omega⟩)

theorem examples : decode 0=some (7,1) ∧ decode 1=none ∧
    decode 2=some (43,0) ∧ decode 6=some (31,3) := by decide +kernel

end CollatzMarks.Origin
