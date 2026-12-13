import CollatzMarks.Mixed.Switch

/-! Mixed binary and ternary labels. An affine proposal suggests a smaller
sender. Two exact shortcut profiles and their slopes check its entire lift.
A route may meet directly or use the two alternatives of the switch. -/
namespace CollatzMarks.Mixed
open IntervalMap

/-- On k ≡ t modulo 3^e, propose p = (num*k+c)/den.
The clocks i and j count shortcuts from k and p respectively. -/
structure Rule where
  e : ℕ
  t : ℕ
  num : ℕ
  den : ℕ
  c : ℤ
  i : ℕ
  j : ℕ
  via : Bool
deriving Repr, DecidableEq

/-- The inverse is a hint. Only the two checked congruences matter. -/
def root (e t b inv r : ℕ) :=
  let m := 3^e
  r + 2^b * (((t+m-r%m)*inv)%m)

theorem address {k e t b d inv : ℕ} (depth : e≤d)
    (low : root e t b inv (k%2^b)<2^b*3^e)
    (trit : root e t b inv (k%2^b)%3^e=t)
    (tag : (k%3^d%3^e == t)=true) :
    ∃ q, 2^b*3^e*q+root e t b inv (k%2^b)=k := by
  let n := root e t b inv (k%2^b)
  have left : k ≡ n [MOD 2^b] := by
    unfold n root
    exact (Nat.mod_modEq ..).symm.trans
      (Nat.left_modEq_add_iff.mpr (dvd_mul_right ..))
  have right : k ≡ n [MOD 3^e] := by
    rw [beq_iff_eq,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ depth)] at tag
    exact tag.trans trit.symm
  have cop := ((by decide : Nat.Coprime 2 3).pow_left b).pow_right e
  have eq : k%(2^b*3^e)=n := Eq.trans ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    ⟨left,right⟩ : k%(2^b*3^e)=n%(2^b*3^e)) (Nat.mod_eq_of_lt low)
  let q := k/(2^b*3^e)
  have start : 2^b*3^e*q+n=k := by
    rw [←eq]
    exact Nat.div_add_mod k _
  exact ⟨q,start⟩

namespace Rule

def accepts (w : Rule) (v : ℕ) := v%3^w.e == w.t

def first (w : Rule) (b inv r : ℕ) := root w.e w.t b inv r

def sender (w : Rule) (x : ℕ) := ((w.num:ℤ)*x + w.c).toNat / w.den

def valid (b d inv r : ℕ) (w : Rule) : Bool :=
  let N := 2^b*3^w.e
  let P := N*w.num/w.den
  let n := w.first b inv r
  let p := w.sender n
  let x := shortcutProfile w.i n
  let y := shortcutProfile w.j p
  let X := 3^x.1*(N/2^w.i)
  let Y := 3^y.1*(P/2^w.j)
  decide (w.e≤d ∧ n<N ∧ n%3^w.e=w.t ∧ 0<p ∧ p<n ∧
    2^w.i∣N ∧ 2^w.j∣P ∧ P≤N ∧
    if w.via then 2≤x.2 ∧ x.2<2*n ∧ X≤2*N ∧ y.2=3*x.2+2 ∧ Y=3*X
    else x.2=y.2 ∧ X=Y)

variable {b d inv r k : ℕ} {w : Rule}

private theorem profile {s M : ℕ} (n q : ℕ) (div : 2^s∣M) :
    Meet (M*q+n) (3^(shortcutProfile s n).1*(M/2^s)*q+(shortcutProfile s n).2) := by
  have h := ordinary_profile s (M/2^s*q) n
  rw [←Nat.mul_assoc,Nat.mul_div_cancel' div,←Nat.mul_assoc] at h
  exact ⟨_,0,h⟩

theorem translate (ok : valid b d inv r w=true) (q : ℕ) :
    ∃ y>0, y<2^b*3^w.e*q+w.first b inv r ∧ Meet (2^b*3^w.e*q+w.first b inv r) y := by
  let N := 2^b*3^w.e
  let P := N*w.num/w.den
  let n := w.first b inv r
  let p := w.sender n
  let x := shortcutProfile w.i n
  let y := shortcutProfile w.j p
  let X := 3^x.1*(N/2^w.i)
  let Y := 3^y.1*(P/2^w.j)
  simp only [valid,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,pos,less,nd,pd,slope,route⟩ := ok
  have l : Meet (N*q+n) (X*q+x.2) := profile n q nd
  have h : Meet (P*q+p) (Y*q+y.2) := profile p q pd
  have live : 0<P*q+p := Nat.add_pos_right _ pos
  have small : P*q+p<N*q+n := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ slope) less
  change if w.via then 2≤x.2 ∧ x.2<2*n ∧ X≤2*N ∧ y.2=3*x.2+2 ∧ Y=3*X
    else x.2=y.2 ∧ X=Y at route
  split at route
  · obtain ⟨two,near,rise,endpt,scale⟩ := route
    rw [scale,endpt,show 3*X*q+(3*x.2+2)=3*(X*q+x.2)+2 by ring] at h
    have close : X*q+x.2<2*(N*q+n) := by
      rw [Nat.mul_add,←Nat.mul_assoc]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ rise) near
    obtain ⟨m,hi,lo,_,hit⟩ := switch l h (by omega) close live small
    exact ⟨m,hi,lo,hit⟩
  rw [←route.1,←route.2] at h
  exact ⟨_,live,small,l.trans h.symm⟩

/-- The same route deals with every integer on the joint label, independent
of how many more trits than e were used to describe the candidate. -/
theorem visit (ok : valid b d inv (k%2^b) w=true) (tag : w.accepts (k%3^d)=true) :
    ∃ p>0, p<k ∧ Meet k p := by
  have facts := ok
  simp only [valid,decide_eq_true_eq] at facts
  obtain ⟨depth,low,trit,_⟩ := facts
  obtain ⟨q,start⟩ := address (k:=k) (e:=w.e) (inv:=inv) depth low trit tag
  have yes := translate ok q
  rw [show 2^b*3^w.e*q+w.first b inv (k%2^b)=k from start] at yes
  exact yes

theorem misses (bad : Minimum k) (ok : valid b d inv (k%2^b) w=true) :
    w.accepts (k%3^d)=false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨_,pos,small,meet⟩ := visit ok hit
  exact small.not_ge (bad.floor pos meet)

end Rule
end CollatzMarks.Mixed
