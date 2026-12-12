import CollatzMarks.ExitBudget.Choice

/-! Keep the ternary record and the orbit component while choosing
the exact rise length and the next turn. -/
namespace CollatzMarks.ExitBudget
open Mirror Mirror.Seventeen

/-- A binary class and any index residue modulo a power of three
meet every positive orbit above any requested floor. -/
theorem inside {z : ℕ} (pos : 0<z) (a b d j B : ℕ) :
    ∃ i, B < i ∧ i ≡ a [MOD 2^b] ∧ i ≡ j [MOD 3^d] ∧ Meet (source i) z := by
  let v := Nat.chineseRemainder (((by decide : Nat.Coprime 2 3).pow_left b).pow_right d) a j
  obtain ⟨t,large,_,go⟩ :=
    Progression.meets_every_address pos (17+b) (31+d) (source v.val) (B+1)
  let i := v.val+2^b*3^d*t
  refine ⟨i,?_,?_,?_,?_⟩
  · have := Nat.le_mul_of_pos_left t (by positivity : 0<2^b*3^d)
    unfold i;omega
  · exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) t)).trans v.property.1
  · exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) t)).trans v.property.2
  rw [show source i=source v.val+2^(17+b)*3^(31+d)*t by
    rw [line,line,pow_add 2 17,pow_add 3 31];unfold i;ring]
  exact go

/-- An odd stride has an inverse modulo every power of two. -/
private theorem choose (e t : ℕ) :
    ∃ a, quotient a ≡ 2^e*t [MOD 2^(e+2)] := by
  let b := 2^(e+2)
  let c := 172282403051149
  let target := 2^e*t
  have big : 1≤b := Nat.two_pow_pos _
  have cp := ((by decide : Nat.Coprime 2 3).pow_left (e+2)).pow_right 31
  let v := Nat.chineseRemainder cp target c
  have large : c≤v.val+3^31*b := by
    have x := Nat.le_mul_of_pos_right (3^31) big
    unfold c;norm_num at x ⊢;omega
  have phase : c ≡ v.val+3^31*b [MOD 3^31] :=
    v.property.2.symm.trans (Nat.left_modEq_add_iff.mpr (dvd_mul_right ..))
  obtain ⟨a,ha⟩ := phase.dvd'
  have eq : quotient a=v.val+3^31*b := by
    change c+3^31*a=_
    rw [←ha,Nat.add_sub_of_le large]
  refine ⟨a,?_⟩
  rw [eq]
  exact (Nat.add_modEq_left_iff.mpr (dvd_mul_left ..)).trans v.property.1

/-- Both turns are realizable for every exact run length 17+e. -/
theorem realize {z : ℕ} (pos : 0<z) (e j d B : ℕ) {c : ℕ} (side : c=1 ∨ c=3) :
    ∃ i u, B < i ∧ i ≡ j [MOD 3^d] ∧ Meet (source i) z ∧
      source i+1=2^(17+e)*u ∧ u%2=1 ∧ (3^(17+e)*u)%4=c := by
  let t := 3^(17+e)*c
  obtain ⟨a,eq⟩ := choose e t
  obtain ⟨i,gt,bin,tri,meet⟩ := inside pos a (e+2) d j B
  have phase : quotient i ≡ 2^e*t [MOD 2^(e+2)] :=
    ((bin.mul_left (3^31)).add_left 172282403051149).trans eq
  have div : 2^e ∣ quotient i := Nat.modEq_zero_iff_dvd.mp
    ((phase.of_dvd (pow_dvd_pow 2 (by omega : e≤e+2))).trans (dvd_mul_right ..).modEq_zero_nat)
  obtain ⟨u,qu⟩ := div
  have start : source i+1=2^(17+e)*u := by rw [given,qu,pow_add,pow_zero,mul_one,Nat.mul_assoc]
  rw [qu,pow_add 2 e 2] at phase
  have chosen : u ≡ t [MOD 4] := Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos e).ne' phase
  have product : 3^(17+e)*u ≡ c [MOD 4] := by
    apply (chosen.mul_left _).trans
    unfold t
    rw [←Nat.mul_assoc,←mul_pow]
    have h := (show 3*3 ≡ 1 [MOD 4] by decide).pow (17+e)
    simpa using h.mul_right c
  have reading : (3^(17+e)*u)%4=c := Eq.trans product (Nat.mod_eq_of_lt (by omega))
  have even : u%2=1 := by
    have odd : 3^(17+e)%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
    have h : (3^(17+e)*u)%2=1 := by omega
    rw [Nat.mul_mod,odd,one_mul,Nat.mod_mod] at h
    exact h
  exact ⟨i,u,gt,tri,meet,start,even,reading⟩

end CollatzMarks.ExitBudget
