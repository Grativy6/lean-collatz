import CollatzMarks.Second.Offset

/-! Subtract the high part only after certifying that the
remainder is positive. The shifted path is an actual path for the
ordinary positive map with exactly the same parity word. -/
namespace CollatzMarks.Second
open Thin Incoming Reverse
open private profile_shift intercept_lt count_le profile_end envelope from CollatzMarks.Window
open private budget_growth weight_le from CollatzMarks.MovingWindow
variable {n r d s p x k t j c B v b u : ℕ}

theorem peel (pos : 0<B) (hit : (shortcut^[t]) v=3^r*k+B) (price : odds t v=r) :
    ∃ w>0, v=2^t*k+w ∧ shortcutProfile t w=(r,B) := by
  have high : 2^t*k≤v := by
    by_contra! low
    have tiny := intercept_lt t (v%2^t) (Nat.mod_lt _ (Nat.two_pow_pos _))
    have q : v/2^t<k :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).mpr (by rw [Nat.mul_comm];exact low)
    have prof : shortcutProfile t v=(r,3^r*k+B) := Prod.ext price ((profile_end ..).trans hit)
    conv_lhs at prof => rw [←Nat.div_add_mod v (2^t)]
    rw [profile_shift,Prod.mk.injEq] at prof
    have hi := prof.2
    rw [prof.1] at tiny hi
    have h := Nat.mul_le_mul_left (3^r) (show v/2^t+1≤k by omega)
    rw [Nat.mul_succ] at h
    omega
  obtain ⟨w,eq⟩ := Nat.exists_eq_add_of_le high
  have prof : shortcutProfile t v=(r,3^r*k+B) := Prod.ext price ((profile_end ..).trans hit)
  rw [eq,profile_shift,Prod.mk.injEq] at prof
  have next : (shortcutProfile t w).2=B := by
    have hi := prof.2
    rw [prof.1] at hi
    exact Nat.add_left_cancel hi
  have positive : 0<w := by
    by_contra! zero
    rw [show w=0 by omega,profile_end,Function.iterate_fixed (by decide : shortcut 0=0)] at next
    omega
  exact ⟨w,positive,eq,Prod.ext prof.1 next⟩

theorem to_integer (odd : (3^r*k+B)%2=1) (pos : 0<B)
    (hit : (collatzStep^[j]) v=3^r*k+B) (ct : oddMoves v j=r) :
    ∃ c w, 0<w ∧ j=2*r+c ∧ v=2^(r+c)*k+w ∧ shortcutProfile (r+c) w=(r,B) := by
  obtain ⟨t,go,how⟩ := Cycle.ordinary_to_short odd hit
  have right := (profile_bill t v).1
  rw [how,ct] at right
  have bill : odds t v=r := right.symm
  have le : odds t v≤t := count_le ..
  obtain ⟨c,eq⟩ := Nat.exists_eq_add_of_le (show r≤t by omega)
  obtain ⟨w,hp,base,prof⟩ := peel pos go bill
  subst t
  exact ⟨c,w,hp,by omega,base,prof⟩

theorem paid (small : p<n) (hit : (collatzStep^[j]) p=x) (odd : x%2=1)
    (ct : oddMoves p j≤d) : 2^d*(x+1)≤3^d*n := by
  have g := budget_growth ct
  rw [hit,weight,if_neg (by omega)] at g
  exact g.trans (Nat.mul_le_mul_left _ ((weight_le p).trans (by omega)))

theorem inside (base : n+1=2^r*u) (small : p<n) (positive : 0<B)
    (odd : x%2=1) (eq : x=2^(b+1)*(3^r*u)+B)
    (hit : (collatzStep^[t]) p=x) (ct : oddMoves p t≤r+d) (rise : 0<r) :
    ∃ i j c w, t=i+j ∧ j=2*r+c ∧ 0<w ∧ w%2=1 ∧
      shortcutProfile (r+c) w=(r,B) ∧
      (collatzStep^[i]) p=2^(b+c+1)*(n+1)+w ∧
      oddMoves p i≤d ∧ 2^d*2^(b+c+1)<3^d := by
  have enough : r≤oddMoves p t := by
    by_contra! low
    have bound := paid small hit odd low.le
    have big : 3^r*u≤x := by
      rw [eq];exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    have bad : 3^r*(n+1) ≤ 3^r*n := calc
      _ = 2^r*(3^r*u) := by rw [base];ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.le_succ_of_le big)).trans bound
    exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) (by positivity : 0<3^r)).not_ge bad
  obtain ⟨i,j,split,par,bill⟩ := Mirror.odd_suffix rise enough
  rw [split,Nat.add_comm,Function.iterate_add_apply] at hit
  rw [split,oddMoves_add,bill] at ct
  have val : x=3^r*(2^(b+1)*u)+B := by rw [eq];ring
  rw [val] at hit odd
  obtain ⟨c,w,pos,len,shift,go⟩ := to_integer odd positive hit bill
  have form : (collatzStep^[i]) p=2^(b+c+1)*(n+1)+w := by
    rw [shift,base];ring
  have cost : oddMoves p i≤d := by omega
  have nonzero : 2∣2^(b+c+1)*(n+1) := dvd_mul_of_dvd_left
    (dvd_pow_self 2 (Nat.succ_ne_zero _)) _
  have h := paid (j:=i) small rfl par cost
  rw [form] at par h
  refine ⟨i,j,c,w,split,len,pos,by omega,go,form,cost,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=n+1)
  rw [Nat.mul_assoc]
  exact lt_of_le_of_lt ((Nat.mul_le_mul_left _ (by omega)).trans h)
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity))

end CollatzMarks.Second
