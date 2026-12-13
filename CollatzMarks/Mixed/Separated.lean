import CollatzMarks.Mixed.Remainder

/-! Compare two alleged unequal-offset contacts by their nonzero
small remainders. A shift in the chosen interval makes the residues
strictly ordered while still below the modulus, so at most one
record can have such a contact. -/
namespace CollatzMarks.Spectrum

variable {u r s t i j f g : ℕ}

private theorem distances (time : 0<t) {d : ℕ} (lo : 4*t≤d) (hi : d≤8*t)
    (a : i<t) (b : j<t) (c : 0<f) (p : f<3^t) (q : g<3^t) :
    3^i*g < (2^d*3^j)*f ∧ (2^d*3^j)*f < 3^(10*t) := by
  have l : 3^i*g < 2^d := calc
    _ ≤ 3^t*3^t := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) a.le) q.le
    _ < 2^(4*t) := by
      rw [pow_mul,←Nat.mul_pow]
      exact Nat.pow_lt_pow_left (by decide : 3*3<2^4) time.ne'
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0<2) lo
  constructor
  · exact l.trans_le ((Nat.le_mul_of_pos_right _ (by positivity : 0<3^j)).trans
      (Nat.le_mul_of_pos_right _ c))
  calc
    _ ≤ (2^(8*t)*3^t)*3^t := Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0<2) hi)
        (Nat.pow_le_pow_right (by decide : 0<3) b.le)) p.le
    _ < 3^(10*t) := by
      rw [pow_mul,pow_mul 3 10,←Nat.mul_pow,←Nat.mul_pow]
      exact Nat.pow_lt_pow_left (by decide : 2^8*3*3<3^10) time.ne'

theorem separated (time : 0<t) (lo : r+5*t≤s) (hi : s≤r+7*t)
    (a : SmallRemainder u t r) (b : SmallRemainder u t s) : False := by
  obtain ⟨i,si,f,pos,p,first⟩ := a
  obtain ⟨j,sj,g,_,q,last⟩ := b
  let d := (s+t-j)-(r+t-i)
  have gap : d+(r+t-i)=s+t-j := by unfold d;omega
  obtain ⟨small,large⟩ := distances (d:=d) time (by unfold d;omega)
    (by unfold d;omega) si sj pos p q
  have scale : (2^d*3^j)*(2^(r+t-i)*3^i*u)=3^i*(2^(s+t-j)*3^j*u) := by
    rw [←gap,pow_add];ring
  have e := (first.mul_left (2^d*3^j)).symm
  rw [scale] at e
  have same := e.trans (last.mul_left (3^i))
  exact small.ne (same.eq_of_lt_of_lt large (small.trans large)).symm

/-- Two record positions suffice. The no-contact statement concerns
every earlier exponent simultaneously, with separate forward clocks. -/
theorem some_record (pos : 0<u) (time : 0<t) (m : ℕ) (far : 20*t≤m) :
    ∃ r, m≤r ∧ r≤m+7*t ∧ High u t r ∧ ¬Hit u t r := by
  obtain ⟨r,lr,ur,a⟩ := record_above pos t m
  by_cases h : Hit u t r
  · obtain ⟨s,ls,us,b⟩ := record_above pos t (m+6*t)
    refine ⟨s,by omega,by omega,b,?_⟩
    intro g
    exact separated time (by omega : r+5*t≤s) (by omega)
      (small_remainder pos (by omega) a h) (small_remainder pos (by omega) b g)
  exact ⟨r,lr,by omega,a,h⟩

theorem no_shortcuts (odd : u%2=1) (time : 2≤t) (m : ℕ) (far : 20*t≤m) :
    ∃ r, m≤r ∧ r≤m+7*t ∧ exitValue u r%4=2 ∧
      ∀ k<r, ∀ i≤r+t, ∀ j≤k+t,
        (shortcut^[i]) (start u r)≠(shortcut^[j]) (start u k) := by
  obtain ⟨r,lo,hi,fresh,block⟩ := some_record (by omega : 0<u) (by omega : 0<t) m far
  exact ⟨r,lo,hi,hard odd (by omega) time fresh,
    fun k small i li j lj h => block ⟨k,small,i,li,j,lj,h⟩⟩

end CollatzMarks.Spectrum
