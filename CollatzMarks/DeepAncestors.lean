import CollatzMarks.ReverseDepth

/-! For every forward radius and every cap on reverse odd updates, some
members of 236201 modulo 4478976 admit a smaller direct checkpoint ancestor
yet defeat the capped search. The reverse path may use any number of halvings. -/

namespace CollatzMarks.Reverse

/-- For every residue two modulo three, some power of two brings it
to minus one to any specified ternary precision. -/
theorem shift_to_neg_one {n : ℕ} (hn : n%3=2) (b : ℕ) : ∃ a : ℕ, 3^b ∣ 2^a*n+1 := by
  have hm : 0 < 3^b := Nat.pow_pos (by decide)
  obtain ⟨v,hv⟩ : ∃ v, n=3*v+2 := ⟨n/3,by omega⟩
  let y := 2*v+1
  have hy : y%2=1 := by dsimp [y]; omega
  have hbase : 3*y+1=2*n := by dsimp [y]; omega
  obtain ⟨z,_,_,_,hz,e,he⟩ := Progression.prescribe_digits hy (3^b-1) b
  have hneg : z+1 ≡ 0 [MOD 3^b] := by
    have h := hz.add_right 1
    rw [Nat.sub_add_cancel hm] at h
    exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  have hdiv : 3^b ∣ z+1 := Nat.modEq_zero_iff_dvd.mp hneg
  refine ⟨2*e,?_⟩
  apply ((by decide : Nat.Coprime 3 2).pow_left b).dvd_of_dvd_mul_left
  have eq : 2*(2^(2*e)*n+1) = 3*(z+1) := by
    rw [pow_mul]
    calc _ = 4^e*(3*y+1)+2 := by rw [hbase]; ring
         _ = _ := by rw [← he]; ring
  rw [eq]
  exact hdiv.trans (dvd_mul_left _ _)

/-- Solve a linear congruence with a natural-number witness. -/
private theorem shift_multiple {c m : ℕ} (h : Nat.Coprime c m) (hm : 0 < m) (v : ℕ) :
    ∃ w : ℕ, m ∣ v + c*w := by
  let z := Nat.chineseRemainder h 0 (m*v-v)
  obtain ⟨w,hw⟩ := Nat.modEq_zero_iff_dvd.mp z.property.1
  refine ⟨w,Nat.modEq_zero_iff_dvd.mp ?_⟩
  rw [← hw]
  have he := z.property.2.add_left v
  rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ hm)] at he
  exact he.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))

/-- Every nonconstant progression of checkpoints contains a whole
subprogression with direct smaller checkpoint ancestors. Its step can
be taken to be the original step times a power of three. -/
theorem direct_subprogression {A B : ℕ} (hA : A%12=5) (hB : 12 ∣ B) (hb : 0 < B) :
    ∃ k h : ℕ, ∀ s : ℕ, let n := A+B*(k+3^h*s)
      ∃ p < n, p%12=5 ∧ Visits p n := by
  obtain ⟨d,v,hv,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' 3 (by decide)
  obtain ⟨a,c,hc⟩ := shift_to_neg_one (by omega : A%3=2) d
  have cop : Nat.Coprime (2^a*v) 3 :=
    ((by decide : Nat.Coprime 2 3).pow_left a).mul_left
      (Nat.prime_three.coprime_iff_not_dvd.mpr hv).symm
  let h := 2*a+8
  obtain ⟨k,hk⟩ := shift_multiple (cop.pow_right h) (Nat.pow_pos (by decide)) c
  refine ⟨k,h,?_⟩
  intro s
  have hodd : (A+B*(k+3^h*s))%2=1 := by
    have hd : 2 ∣ B*(k+3^h*s) := ((by decide : 2 ∣ 12).trans hB).trans (dvd_mul_right _ _)
    omega
  apply ancestor_of_power (a:=a) hodd
  have eq : 2^a*(A+B*(k+3^h*s))+1 =
      3^d*(c+2^a*v*k) + 3^h*(2^a*B*s) := by
    calc
      _ = (2^a*A+1) + 2^a*B*k + 3^h*(2^a*B*s) := by ring
      _ = _ := by rw [hc,he]; ring
  rw [eq]
  exact dvd_add (hk.trans (dvd_mul_left _ _)) (dvd_mul_right _ _)

/-- Fix sufficiently many ternary digits of the index to permit a reverse
descent, keeping the initial ternary digits required for the obstruction. -/
theorem reverse_digits (H : ℕ) :
    ∃ a b d : ℕ, d < 3^b ∧ ∀ q : ℕ, q % 3^b = d →
      3^(H+1) ∣ q ∧ 3^(2*a+8) ∣ 2^a*(5+108*q)+1 := by
  obtain ⟨a,v,hv⟩ := shift_to_neg_one (by decide : 5%3=2) (H+4)
  let M := 3^(2*a+8)
  have hm : 0 < M := Nat.pow_pos (by decide)
  obtain ⟨w,hw⟩ := shift_multiple
    (((by decide : Nat.Coprime 2 3).pow_left (a+2)).pow_right (2*a+8)) hm v
  let b := H+1+(2*a+8)
  let k := 3^(H+1)*w
  have hk : 2^a*(5+108*k)+1 = 3^(H+4)*(v+2^(a+2)*w) := by
    calc
      _ = (2^a*5+1)+2^a*108*k := by ring
      _ = _ := by rw [hv]; dsimp [k]; ring
  have first : M ∣ 2^a*(5+108*k)+1 := by
    rw [hk]; exact hw.trans (dvd_mul_left _ _)
  refine ⟨a,b,k % 3^b,Nat.mod_lt _ (Nat.pow_pos (by decide)),?_⟩
  intro q he
  have hd : q ≡ k [MOD 3^b] := he
  have hlow := hd.of_dvd (pow_dvd_pow 3 (show H+1 ≤ b by dsimp [b]; omega))
  have hhigh := hd.of_dvd (pow_dvd_pow 3 (show 2*a+8 ≤ b by dsimp [b]; omega))
  exact ⟨Nat.modEq_zero_iff_dvd.mp (hlow.trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))),
    Nat.modEq_zero_iff_dvd.mp (((((hhigh.mul_left 108).add_left 5).mul_left (2^a)).add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr first))⟩

/-- No fixed forward allowance and fixed reverse odd budget suffice even
on inputs where direct reversal really works. Such inputs can be placed
arbitrarily high in any specified positive component. -/
theorem unbounded_reverse_depth {target : ℕ} (htarget : 0 < target) (F R B : ℕ) :
    ∃ n > B, n%4478976 = 236201 ∧ Meet n target ∧
      (∃ p < n, p%12=5 ∧ Visits p n) ∧
      ∀ i ≤ F, ∀ p < n, p%12=5 → ∀ j : ℕ, (collatzStep^[i]) n = (collatzStep^[j]) p →
        R < oddMoves p j := by
  let H := F+3*R+8
  obtain ⟨a,b,d,hd,hforce⟩ := reverse_digits H
  have pos : ∀ k ∈ List.replicate H 1, 0 < k := by simp
  obtain ⟨q,hq,hmod,hm,y,hrun⟩ :=
    Handoff.word_at_index htarget (List.replicate H 1) pos b d B hd
  obtain ⟨h3,hpower⟩ := hforce q hmod
  obtain ⟨u,_,hu,_⟩ := hrun.ones_parameters
  have h2 : 2^(H+1) ∣ 5+81*q := ⟨u,by omega⟩
  have addr := Handoff.address_of_powers
    ((pow_dvd_pow 2 (show 9 ≤ H+1 by dsimp [H]; omega)).trans h2)
    ((pow_dvd_pow 3 (show 4 ≤ H+1 by dsimp [H]; omega)).trans h3)
  have meet : Meet (5+108*q) target :=
    (show Meet (5+108*q) (4+81*q) from ⟨3,0,Handoff.three_after_seven q⟩).trans hm
  refine ⟨5+108*q, by omega,addr,meet,ancestor_of_power (by omega) hpower,?_⟩
  intro i hi p hl hp j he
  by_contra! bound
  have hclock := clock_lt hl he
  exact Handoff.no_early_five_companion h2 h3 hp hl (by dsimp [H]; omega : i ≤ H)
    (by dsimp [H]; omega : j ≤ H) he

end CollatzMarks.Reverse
