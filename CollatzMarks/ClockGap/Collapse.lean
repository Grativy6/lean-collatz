import CollatzMarks.ClockGap.Conflict

/-! The price comparison leaves just two inherited targets.
They are the original top and the side entrance considered in
the four-halving proof. -/
namespace CollatzMarks.ClockGap
open Thin
open private count_le from CollatzMarks.Window
variable {p h r k x s b v : ℕ}

theorem routes (unit : p%3≠0) (long : 3*s+2*k+8≤r)
    (pos : 2≤s) (hit : (shortcut^[b]) p=v)
    (div : 3^(r+1)∣2^s*v+1) (cap : odds b p≤r+14+k)
    (rise : 2^r≤x+1) (gap : 8*p<5*(x+1))
    (height : 3^r*(x+1)≤2^(r+s)*(v+1)) :
    ∃ t, ((shortcut^[t]) p=2^s*v ∧ odds t p=odds b p) ∨
      (3*((shortcut^[t]) p)+2=2^s*v ∧ odds t p+1=odds b p) := by
  let e := b-odds b p
  have bound : odds b p≤b := count_le ..
  have eq : odds b p+e=b := Nat.add_sub_of_le bound
  have norm := (Side.scaled eq).2
  rw [hit] at norm
  have price := expensive cap (by omega : s+k+11≤r) rise gap height
    (by rw [eq];exact norm : 2^(odds b p+e)*(v+1)≤3^odds b p*(p+2^e))
  obtain ⟨many,excluded⟩ := conflict cap long price
  obtain ⟨t,span⟩ := Nat.exists_eq_add_of_le' (show s≤b by omega)
  let a := (shortcut^[t]) p
  let j := odds s a
  have endpt : (shortcut^[s]) a=v := by
    unfold a;rw [←Function.iterate_add_apply,Nat.add_comm,←span,hit]
  have cost : odds t p+j=odds b p := by
    unfold j a;rw [←LocalFloor.score_add,←span]
  have lo : j≤s := count_le ..
  let u := s-j
  have sum : j+u=s := Nat.add_sub_of_le lo
  have dv := (pow_dvd_pow 3 (by omega : j≤r+1)).trans div
  obtain ⟨c,live,low,near⟩ := offset (by omega) endpt sum dv
  change 3^j*(a+c)=_ at near
  by_cases one : c=1
  · subst c
    have small : j≤1 := only_one (by omega) endpt near
    refine ⟨t,?_⟩
    change a=_ ∧ _ ∨ 3*a+2=_ ∧ _
    interval_cases j <;> norm_num at near <;> omega
  have extra : 3^(r-j+1)∣a+c := by
    rw [←near,show r+1=j+(r-j+1) by omega,pow_add 3 j] at div
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<3^j) div
  have capT : odds t p≤t := count_le ..
  have contradiction := forced unit cost (by omega) low sum extra many (by omega)
  omega

end CollatzMarks.ClockGap
