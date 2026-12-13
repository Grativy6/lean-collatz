import CollatzMarks.FourGuests.First

/-! The first-meeting clock and the complete roster have
different information requirements. Keep as many low binary
digits as desired and change just the incoming ternary label. -/
namespace CollatzMarks.FourGuests
open Beyond IntervalMap
variable {n k u v z : ℕ}

theorem Row.copy (c : Row n k u v) (pos : 0<z) (bits a B : ℕ) :
    ∃ y>B, y ≡ n [MOD 2^bits] ∧ y%3=a%3 ∧ Meet y z ∧ ∃ s t, Row y k s t := by
  let l := bits+(3*k+4)
  let x := Nat.chineseRemainder (((by decide : Nat.Coprime 2 3).pow_left l).pow_right 1) n a
  obtain ⟨j,large,_,meet⟩ := Progression.meets_every_address pos l 1 x.val (n+B+1)
  let y := x.val+2^l*3^1*j
  have big : n+B<y := by
    have := Nat.le_mul_of_pos_left j (by positivity : 0<2^l*3^1)
    unfold y;omega
  have binary : y ≡ n [MOD 2^l] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) _)).trans x.property.1
  have trit : y ≡ a [MOD 3^1] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) _)).trans x.property.2
  refine ⟨y,by omega,binary.of_dvd (pow_dvd_pow 2 (by unfold l;omega)),trit,meet,?_⟩
  have share := binary.of_dvd (pow_dvd_pow 2 (by unfold l;omega : 3*k+4≤l))
  obtain ⟨m,eq⟩ := (Nat.modEq_iff_exists_eq_add (by omega : n≤y)).mp share.symm
  refine ⟨u+16*m,v+2*(3^(2*k)*m),c.big,?_,?_,?_⟩
  · rw [eq,pow_add,Nat.add_right_comm, c.source]
    ring
  · rw [Nat.mul_add 8,Nat.add_right_comm,c.phase]
    ring
  have := c.par
  omega

theorem exists_row (hi : 10≤k) :
    ∃ n u v, Row n k u v := by
  let u := 9^k*15
  have one := (by decide : (9*9) ≡ 1 [MOD 16]).pow k
  rw [mul_pow,one_pow] at one
  have eq : 9^k*u%16=15 := by
    unfold u;rw [←Nat.mul_assoc]
    exact (one.mul_right 15).trans (by decide : 1*15 ≡ 15 [MOD 16])
  have large := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤3*k)
  have live : 0<u := by unfold u;positivity
  have := Nat.le_mul_of_pos_right (2^(3*k)) live
  obtain ⟨v,c⟩ := row (n:=2^(3*k)*u-5) hi (by omega) eq
  exact ⟨_,_,_,c⟩

theorem no_binary_count (high : 18≤k) (pos : 0<z) (bits B : ℕ) :
    ∃ x>B, ∃ y>B, x ≡ y [MOD 2^bits] ∧ Meet x z ∧ Meet y z ∧
      (∀ i, Clear x 1 i ↔ i<5*k+4) ∧ (∀ i, Clear y 1 i ↔ i<5*k+4) ∧
      (∀ p j a, Visit x k 1 p j a ↔ (p,j,a)∈roster x k 1) ∧
      (∀ p j a, Visit y k 1 p j a ↔ (p,j,a)∈roster y k 1) ∧
      ((roster x k 1).map Prod.fst).Nodup ∧ ((roster y k 1).map Prod.fst).Nodup ∧
      (roster x k 1).length=4 ∧ (roster y k 1).length=5 := by
  obtain ⟨_,_,_,seed⟩ := exists_row (k:=k) (by omega)
  obtain ⟨x,big,left,trit,meet,_,_,l⟩ := seed.copy pos bits 0 B
  obtain ⟨y,tall,right,other,join,_,_,r⟩ := seed.copy pos bits 1 B
  norm_num at trit other
  have tx : x%3^1≤1 := by norm_num;omega
  have ty : y%3^1≤1 := by norm_num;omega
  obtain ⟨lx,nx,hx⟩ := l.deep high le_rfl tx
  obtain ⟨ly,ny,hy⟩ := r.deep high le_rfl ty
  exact ⟨x,big,y,tall,left.trans right.symm,meet,join,l.first tx,r.first ty,
    lx,ly,nx,ny,by simpa [trit] using hx,by simpa [other] using hy⟩

end CollatzMarks.FourGuests
