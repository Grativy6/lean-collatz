import CollatzMarks.Mirror.Alignment

/-! On a fixed original a minimum-cost partner is unique, even if
several mirror seeds realize the same clock on different originals. -/
namespace CollatzMarks.Mirror
open Reverse
variable {b : Bool} {r d s h a a' u u' p q : ℕ}

/-- Two aligned readings for one seed coincide to the full precision. -/
theorem Aligns.agree (left : Aligns b s h u a) (right : Aligns b s h u' a) :
    u ≡ u' [MOD 3^(s+b.toNat)] := by
  have eq := Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.trans left (Nat.ModEq.symm right))
  exact eq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left _).pow_right _).gcd_eq_one

theorem Aligns.move (left : Aligns b s h u a)
    (eq : u' ≡ u [MOD 3^(s+b.toNat)]) : Aligns b s h u' a :=
  ((eq.mul_left _).add_right _).trans left

theorem Matches.move (yes : Matches b r d s h u)
    (eq : u' ≡ u [MOD 3^(s+b.toNat)]) : Matches b r d s h u' := by
  obtain ⟨a,root,left⟩ := yes
  exact ⟨a,root,left.move eq⟩

namespace Price

theorem seed_lt (P : Price b r d s h) (root : Seed (r+d) h a) :
    a<3^(s-1) := by
  have strict : fee b*2^s*a < 3^s := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2^r*3^d)
    calc
      _ = fee b*2^s*(2^r*3^d*a) := by ring
      _ ≤ fee b*2^s*(2^h*4) := Nat.mul_le_mul_left _ (P.small root)
      _ < _ := P.fits
  have f : 1≤fee b := by cases b <;> decide
  have gain : 2^s*a<3^s := lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ f)) strict
  have enough : 2≤s := by
    have := P.paid
    by_contra! lo
    rw [show s=1 by omega,pow_one,pow_one] at gain
    have := root.1
    omega
  have factor : 3≤2^s := (by decide : 3≤2^2).trans (Nat.pow_le_pow_right (by decide) enough)
  have bound := (Nat.mul_le_mul_right _ factor).trans_lt gain
  have eq : 3^s=3*3^(s-1) := by
    rw [←pow_succ',Nat.sub_add_cancel P.paid]
  rw [eq] at bound
  exact Nat.lt_of_mul_lt_mul_left bound

/-- On two successful readings the low s−1 trits already distinguish
the seeds. The common offset cancels even in the marked case. -/
theorem identify (P : Price b r d s h) (ra : Seed (r+d) h a)
    (rb : Seed (r+d) h a') (left : Aligns b s h u a) (right : Aligns b s h u' a')
    (same : u ≡ u' [MOD 3^(s-1)]) : a=a' := by
  have div := pow_dvd_pow 3 (by omega : s-1≤s+b.toNat)
  have equal := ((Nat.ModEq.symm left).of_dvd div).trans
    (((same.mul_left (2^(h+2))).add_right 1).trans ((show
      2^(h+2)*u'+1 ≡ a'+3^(s-b.toNat)*phaseCode b (s-b.toNat) [MOD 3^(s+b.toNat)]
      from right).of_dvd div))
  exact (Nat.ModEq.add_right_cancel' _ equal).eq_of_lt_of_lt (P.seed_lt ra) (P.seed_lt rb)

theorem unique (P : Price b r d s h) (left : Passage b r d s h u p)
    (right : Passage b r d s h u q) : p=q := by
  obtain ⟨a,x,v,ra,xa,vx,hp⟩ := left
  obtain ⟨a',y,z,rb,yb,zy,hq⟩ := right
  have eq := P.identify ra rb (hp.aligns P.paid xa vx) (hq.aligns P.paid yb zy) Nat.ModEq.rfl
  have read : 3^(s-b.toNat)*v=3^(s-b.toNat)*z := by rw [←vx,←zy];omega
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^(s-b.toNat)) read
  subst z
  exact hp.unique hq

theorem only_partner (P : Price b r d s h) {w i j : ℕ}
    (start : w+1=2^r*3^d*u)
    (lp : p<w) (mp : b=true → p%12=5) (fp : fresh w p (2*r-1) i) (cp : oddMoves p i≤r+d+s)
    (lq : q<w) (mq : b=true → q%12=5) (fq : fresh w q (2*r-1) j) (cq : oddMoves q j≤r+d+s) :
    p=q ∧ i=j := by
  obtain ⟨ti,_,hp⟩ := P.extract start lp mp fp cp
  obtain ⟨tj,_,hq⟩ := P.extract start lq mq fq cq
  exact ⟨P.unique hp hq,ti.trans tj.symm⟩

/-- Within any fixed low s−1 trits there is at most one successful
refinement to the requested precision, and its low digits suffice. -/
theorem refinement (P : Price b r d s h) (yes : Matches b r d s h u)
    (short : u' ≡ u [MOD 3^(s-1)]) :
    Matches b r d s h u' ↔ u' ≡ u [MOD 3^(s+b.toNat)] := by
  refine ⟨?_,yes.move⟩
  rintro ⟨a,ra,ha⟩
  obtain ⟨a',rb,hb⟩ := yes
  have := P.identify ra rb ha hb short
  subst a'
  exact ha.agree hb

end Price
end CollatzMarks.Mirror
