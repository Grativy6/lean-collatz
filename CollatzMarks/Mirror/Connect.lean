import CollatzMarks.Mirror.Extract
import CollatzMarks.Mirror.Density
import CollatzMarks.OrdinaryPeriod

/-! Recover an ordinary positive meeting from the arithmetic record.
For short clocks the proved cycle floor guarantees that the meeting is fresh. -/
namespace CollatzMarks.Mirror
open Reverse LongReturn
open private less from CollatzMarks.Mirror.Realize

variable {b : Bool} {r d s h p w u x v : ℕ}

/-- Rebuild the prefix even if the unmarked partner is divisible by three. -/
theorem Origin.run (origin : Origin b s v p) (hs : 0<s)
    (term : x+1=3^(s-b.toNat)*v) :
    0<p ∧ (b=true → p%12=5) ∧ (collatzStep^[2*s+b.toNat]) p=x ∧
      oddMoves p (2*s+b.toNat)=s ∧ 3^s*(p+1)≤fee b*2^s*(x+1) := by
  cases b with
  | false =>
    change p+1=2^s*v at origin
    change x+1=3^s*v at term
    obtain ⟨hit,ct⟩ := ones origin term
    have even := dvd_mul_of_dvd_left (dvd_pow_self 2 hs.ne') v
    refine ⟨by omega,by simp,hit,ct,?_⟩
    rw [show fee false=1 by rfl,one_mul,origin,term,Nat.mul_left_comm]
  | true =>
    obtain _|k := s
    · omega
    change p%12=5 ∧ 3*p+5=4*2^k*v at origin
    change x+1=3^k*v at term
    rw [Nat.mul_assoc] at origin
    have phase : 2^k*v%9=5 := by omega
    obtain ⟨q,hq,hit,ct,price,eq⟩ := attach term phase
    rw [term] at eq
    have target : 3*q+5=4*(2^k*v) := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^k)
      rw [eq];ring
    have same : p=q := by omega
    rw [same,show 2*(k+1)+true.toNat=3+2*k by simp;omega]
    refine ⟨by omega,fun _ => hq,hit,by omega,?_⟩
    rw [show fee true=2 by rfl,pow_succ 2 k]
    exact price.le.trans_eq (by ring)

/-- Both clocks are too short for a nontrivial cycle, or the endpoint
is too large to repeat in that time. Both conditions are sufficient. -/
def Clear (b : Bool) (r d s h u : ℕ) : Prop :=
  let B := max (2*r-1) (partnerClock b r d s h)
  B<24857 ∨ 4^B≤u

private theorem never_early {p j y : ℕ} (go : (collatzStep^[j]) p=y)
    (big : 4<y) (short : j<24857) (i : ℕ) (lt : i<j) : (collatzStep^[i]) p≠y := by
  intro early
  have cycle : (collatzStep^[j-i]) y=y := by
    rw [←early,←Function.iterate_add_apply,Nat.sub_add_cancel lt.le,go,early]
  have := Cycle.ordinary_period big (by omega) cycle
  omega

private theorem distinct {i j y : ℕ}
    (left : (collatzStep^[i+1]) w=y) (right : (collatzStep^[j+1]) p=y)
    (different : (collatzStep^[i]) w≠(collatzStep^[j]) p) (big : 4<y)
    (ok : max (i+1) (j+1)<24857 ∨ 4^(max (i+1) (j+1))≤y) :
    fresh w p (i+1) (j+1) := by
  rcases ok with short|high
  · have only := ClockGap.corner left right
      (fun a le => never_early left big (by omega) a (by omega))
      (fun a le => never_early right big (by omega) a (by omega)) different
    exact ⟨left.trans right.symm,fun a lt c le eq => lt.ne ((only a lt.le c le).mp eq).1⟩
  exact LongReturn.first left right different (le_max_left ..) (le_max_right ..) high

/-- The ordinary meeting needs no cycle assumption. -/
theorem Price.connect (P : Price b r d s h) (start : w+1=2^r*3^d*u)
    (pass : Passage b r d s h u p) :
    0<p ∧ p<w ∧ (b=true → p%12=5) ∧
    (collatzStep^[2*r-1]) w=(collatzStep^[partnerClock b r d s h]) p ∧
    oddMoves p (partnerClock b r d s h)=r+d+s ∧
    (Clear b r d s h u → fresh w p (2*r-1) (partnerClock b r d s h)) := by
  obtain ⟨a,x,v,root,balance,term,origin⟩ := pass
  have pos : 0<u := by by_contra! hu;rw [show u=0 by omega,mul_zero] at start;omega
  have long : 2^r∣w+1 := ⟨3^d*u,by rw [start,Nat.mul_assoc]⟩
  let y := (collatzStep^[2*r]) w
  have rise : y+1=3^(r+d)*u := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r)
    rw [show 2^r*(y+1)=3^r*(w+1) from row long,start,pow_add];ring
  obtain ⟨live,mark,lead,paid,cost⟩ := origin.run P.paid term
  have small := less root.1 pos start balance cost P.fits
  obtain ⟨hit,price⟩ := (opposite rise).mpr
    ⟨a,root.1,root.2.2.1,root.2.2.2,by rwa [Nat.add_sub_cancel_left]⟩
  have right : (collatzStep^[2*s+b.toNat+(r+d+h)]) p=4*y := by
    rw [Nat.add_comm,Function.iterate_add_apply,lead,hit]
  have last : (collatzStep^[partnerClock b r d s h]) p=2*y := by
    rw [partnerClock,Function.iterate_succ_apply',right,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
    omega
  have bill : oddMoves p (partnerClock b r d s h)=r+d+s := by
    rw [partnerClock,oddMoves,right,oddUpdate,if_pos (by omega),oddMoves_add,paid,lead,price]
    omega
  have hr := P.rise
  have wy : w≤y := by
    have H := Nat.mul_le_mul_right (w+1) (Nat.pow_le_pow_left (by decide : 2≤3) r)
    rw [←row long] at H
    have := Nat.le_of_mul_le_mul_left H (Nat.two_pow_pos r)
    unfold y;omega
  have wo : w%2=1 := by have := (dvd_pow_self 2 hr.ne').trans long;omega
  have big : 4<2*y := by omega
  obtain _|k := r
  · omega
  obtain ⟨odd,_,left,_⟩ := branch long
  rw [show 2*(k+1)-1=2*k+1 by omega]
  refine ⟨live,small,mark,left.trans last.symm,bill,?_⟩
  intro clear
  unfold Clear at clear
  rw [show 2*(k+1)-1=2*k+1 by omega] at clear
  apply distinct left last _ big
  · refine clear.imp_right fun bound => bound.trans ?_
    have := Nat.le_mul_of_pos_left u (by positivity : 0<3^(k+1+d))
    omega
  · rw [right];omega

theorem Price.atMost_iff (P : Price b r d s h) (start : w+1=2^r*3^d*u)
    (clear : Clear b r d s h u) :
    AtMost b r w (r+d+s) ↔ ∃ p, Passage b r d s h u p := by
  constructor
  · rintro ⟨_,_,p,j,small,mark,first,cap⟩
    exact ⟨p,(P.extract start small mark first cap).2.2⟩
  rintro ⟨p,pass⟩
  obtain ⟨_,small,mark,_,paid,first⟩ := P.connect start pass
  exact ⟨P.rise,⟨3^d*u,by rw [start,Nat.mul_assoc]⟩,p,_,small,mark,first clear,paid.le⟩

end CollatzMarks.Mirror
