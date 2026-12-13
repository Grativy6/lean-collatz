import CollatzMarks.Second.Travel

/-! A uniform finite reading at any fixed surplus. The exponent
3d+4 is a sufficient binary precision, with no optimality claim. -/
namespace CollatzMarks.Second
open IntervalMap PairArrival Entrance
variable {x y n r s d m c : ℕ}

private theorem at_scale (same : x ≡ y [MOD 3^d]) (pos : 0<c)
    (a : 2^m∣c*(x+1)) (b : 2^m∣c*(y+1)) : test m d c x=test m d c y := by
  obtain ⟨u,left⟩ := a
  obtain ⟨v,right⟩ := b
  rw [test,test,column_eq same _ _ left right pos]

theorem first_same (tx : Turn x r) (ty : Turn y r) (long : 2≤r)
    (hx : 6^d≤x) (hy : 6^d≤y) (same : x ≡ y [MOD 3^d]) :
    Has x r d ↔ Has y r d := by
  have run (p : ℕ) (t : Turn p r) : 2^r∣p+1 := ⟨_,t.choose_spec.1⟩
  have short (p : ℕ) (t : Turn p r) : 2^(min r (2*d+1))∣1*(p+1) := by
    rw [one_mul];exact (pow_dvd_pow 2 (min_le_left ..)).trans (run p t)
  have other (p : ℕ) (t : Turn p r) : 2^(min (r+1) (2*d+1))∣2*(p+1) := by
    apply (pow_dvd_pow 2 (min_le_left ..)).trans
    rw [pow_succ'];exact Nat.mul_dvd_mul_left _ (run p t)
  rw [all_budgets tx long hx,all_budgets ty long hy,clipped,clipped,
    at_scale same (by decide) (short x tx) (short y ty),
    at_scale same (by decide) (other x tx) (other y ty)]

theorem Opportunity.transfer (ok : Opportunity x r d)
    (tx : Turn x r) (ty : Turn y s) (long : 2≤r)
    (bits : x ≡ y [MOD 2^(3*d+4)]) (trits : x ≡ y [MOD 3^d]) :
    Opportunity y s d := by
  obtain ⟨i,b,c,a,B,w,live,room,shape,pay,pass⟩ := ok
  have first := shape.first_bound pay
  have second := shape.next_bound (by omega) pay
  have order := length_eq tx ty (by omega) bits
  subst s
  have same := second_bits (i:=i) tx ty long (bits.of_dvd (pow_dvd_pow 2 (by omega)))
  have lift : 2^i∣halfway y r+1 :=
    Nat.dvd_of_mod_eq_zero ((show (halfway y r+1)%2^i=(halfway x r+1)%2^i from (same.add_right 1).symm).trans
      (Nat.mod_eq_zero_of_dvd room))
  rw [carry_tag trits] at pass
  exact ⟨i,b,c,a,B,w,live,lift,shape,pay,pass⟩

theorem reader (tx : Turn x r) (ty : Turn y s) (a : 2≤r) (b : 2≤s)
    (hx : 6^d≤x) (hy : 6^d≤y)
    (bits : x ≡ y [MOD 2^(3*d+4)]) (labels : x ≡ y [MOD 3^d]) :
    Later x r d ↔ Later y s d := by
  have initial : Has x r d ↔ Has y s d := by
    by_cases eq : r=s
    · subst s;exact first_same tx ty a hx hy labels
    have l : 2*d+1≤r := by
      by_contra! low
      exact eq (length_eq tx ty (by omega) bits).symm
    have h : 2*d+1≤s := by
      by_contra! low
      exact eq (length_eq ty tx (by omega) bits.symm)
    exact same_answer tx ty a b hx hy l h labels
  rw [two_runs tx a hx,two_runs ty b hy,initial]
  exact or_congr_right ⟨fun ok => ok.transfer tx ty a bits labels,
    fun ok => ok.transfer ty tx b bits.symm labels.symm⟩

theorem finite_bound {i b a B w : ℕ} (live : 2 ≤ i) (shape : Shape r i b c a B w)
    (pay : Pays d b c) :
    r+2≤d ∧ i≤2*d+5 ∧ b+c+1<d ∧ a<2^d ∧ B<2^d ∧ w<2^d := by
  have bound : b+c+1<d := by
    by_contra! big
    have no : 3^d ≤ 2^d * 2^(b+c+1) := calc
      _ ≤ 4^d := Nat.pow_le_pow_left (by decide) _
      _ = 2^d*2^d := by rw [←mul_pow,show (2:ℕ)*2=4 by decide]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) big)
    exact (not_lt_of_ge no) pay
  have edge := shape.below
  have hi := Nat.pow_lt_pow_right (by decide : 1<2) bound
  have le := Nat.pow_le_pow_right (by decide : 0<2) (show b+1≤b+c+1 by omega)
  have price := shape.2.2.1
  exact ⟨shape.first_bound pay,shape.next_bound (by omega) pay,bound,
    by omega,by omega,edge.trans hi⟩

end CollatzMarks.Second
