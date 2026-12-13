import CollatzMarks.Mixed.Records

/-! A record can meet an earlier member inside the two clocks only
near its own starting end. Such an encounter leaves a nonzero small
remainder after reduction modulo a large power of three. -/
namespace CollatzMarks.Spectrum

variable {u r t i j k a b c d e f : ℕ}

private theorem power_cancel (pos : 0<u) (eq : 2^a*3^b*u=2^c*3^d*u) : a=c := by
  have base := Nat.eq_of_mul_eq_mul_right pos eq
  have le {m n x y : ℕ} (same : 2^m*3^x=2^n*3^y) : m≤n := by
    by_contra! gt
    have dvd : 2^(n+1)∣2^n*3^y := by
      rw [←same]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 gt) _
    rw [pow_succ] at dvd
    have even := (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos n)).mp dvd
    have odd := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=y))
    omega
  exact le_antisymm (le base) (le base.symm)

private theorem residue (h : t≤b) (a u e : ℕ) :
    2^a*3^b*u+e ≡ e [MOD 3^t] :=
  Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (pow_dvd_pow 3 h) _) _)

private theorem both_late (pos : 0<u) (left : t≤b) (right : t≤d)
    (small : e<3^t) (also : f<3^t)
    (hit : 2^a*3^b*u+e=2^c*3^d*u+f) : a=c := by
  have same := (residue left a u e).symm.trans
    ((show 2^a*3^b*u+e ≡ 2^c*3^d*u+f [MOD 3^t] from hit ▸ Nat.ModEq.refl _).trans
      (residue right c u f))
  rw [same.eq_of_lt_of_lt small also] at hit
  exact power_cancel pos (Nat.add_right_cancel hit)

theorem near (pos : 0<u) (far : 20*t≤r) (hi : i≤r+t) (hj : j≤k+t)
    (hit : value u r t i=value u k t j) : 10*t≤k := by
  by_contra! low
  have bad : 3^(k+t)<2^r := calc
    _ < 3^(11*t) := Nat.pow_lt_pow_right (by decide : 1<3) (by omega)
    _ ≤ 2^(20*t) := by
      rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide : 3^11≤2^20) _
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0<2) far
  exact (Nat.mul_lt_mul_of_pos_right bad pos).not_ge
    ((bounds pos hi).1.trans (hit.le.trans (bounds pos hj).2))

private theorem earlier_small (pos : 0<u) (big : 3*t≤k) (soon : j<t) :
    value u k t j≤3^k*u := by
  rw [early pos (by omega : j≤k)]
  apply Nat.mul_le_mul_right
  have h : 2^(3*t)*3^t≤3^(3*t) := by
    rw [pow_mul,pow_mul,←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide : 2^3*3≤3^3) _
  have bound : 2^k*3^t≤3^k := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' big
    rw [pow_add,pow_add,Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) _) h
  rw [show k+t-j=k+(t-j) by omega,pow_add,Nat.mul_assoc]
  apply le_trans _ bound
  apply Nat.mul_le_mul_left
  have gain := Nat.mul_le_mul_right (3^j) (Nat.pow_le_pow_left (by decide : 2≤3) (t-j))
  rwa [←pow_add,Nat.sub_add_cancel soon.le] at gain

/-- Every clock has an exact leading term and a small remainder.
The remainder is zero for observations during the forced rise. -/
theorem frame (pos : 0<u) (hi : i≤r+t) :
    ∃ b e, min i r≤b ∧ e<3^t ∧ (i≤r → e=0) ∧
      value u r t i=2^(r+t-i)*3^b*u+e := by
  by_cases le : i≤r
  · exact ⟨i,0,min_le_left ..,by positivity,fun _ => rfl,early pos le t⟩
  obtain ⟨b,e,lo,_,small,s⟩ := late pos (le_of_not_ge le) hi
  exact ⟨b,e,(min_le_right ..).trans lo,small,fun h => (le h).elim,s⟩

def SmallRemainder (u t r : ℕ) :=
  ∃ i<t, ∃ f, 0<f ∧ f<3^t ∧
    2^(r+t-i)*3^i*u ≡ f [MOD 3^(10*t)]

theorem unequal_clocks (pos : 0<u) (far : 20*t≤r)
    (lt : k<r) (hi : i≤r+t) (hj : j≤k+t)
    (h : (shortcut^[i]) (start u r)=(shortcut^[j]) (start u k))
    (miss : r+t-i≠k+t-j) : SmallRemainder u t r := by
  have eq : value u r t i=value u k t j := by rw [value,value,h]
  have big := near pos far hi hj eq
  obtain ⟨b,e,bi,se,pre,first⟩ := frame pos hi
  obtain ⟨d,f,dj,sf,prior,last⟩ := frame pos hj
  have match_values := first.symm.trans (eq.trans last)
  have unequal : e≠f := by
    intro same
    rw [same] at match_values
    exact miss (power_cancel pos (Nat.add_right_cancel match_values))
  have long : t≤j := by
    by_contra! soon
    have notEarly : r < i := lt_of_not_ge fun le =>
      unequal ((pre le).trans (prior (by omega)).symm)
    have large : 3^r*u≤value u r t i := by
      rw [first]
      have base := Nat.pow_le_pow_right (by decide : 0<3)
        (show r≤b by omega)
      exact Nat.le_add_right_of_le (Nat.mul_le_mul_right _
        (base.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))
    exact (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1<3) lt) pos).not_ge
      (large.trans (eq.le.trans (earlier_small pos (by omega) soon)))
  have soon : i<t := by
    by_contra! later
    exact miss (both_late pos (by omega) (by omega) se sf match_values)
  have prezero := pre (by omega)
  have large : 10*t≤d := by
    have : k<j := lt_of_not_ge fun le => unequal (prezero.trans (prior le).symm)
    omega
  refine ⟨i,soon,f,by omega,sf,?_⟩
  rw [←early pos (by omega : i≤r),eq,last]
  exact residue large _ _ _

theorem small_remainder (pos : 0<u) (far : 20*t≤r) (fresh : High u t r)
    (within : Hit u t r) : SmallRemainder u t r := by
  obtain ⟨k,lt,i,hi,j,hj,h⟩ := within
  exact unequal_clocks pos far lt hi hj h (misaligned fresh lt hi hj h)

end CollatzMarks.Spectrum
