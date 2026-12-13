import CollatzMarks.Climbs.Lift

/-! Every finite reading occurs above any floor and in every
positive component. The height and divisibility side conditions
are automatic once u is sufficiently large. -/
namespace CollatzMarks.Climbs
open IntervalMap
variable {n k u H q x : ℕ}

theorem ready_above (c : Site n k u H q) (odd : q%2=1) (big : 4*4^H<u) :
    Ready n k u H q := by
  have height := Nat.le_mul_of_pos_left u (by positivity : 0<3^(2*k+2))
  refine ⟨c,odd,big.trans_le height,?_⟩
  have depth := Nat.pow_le_pow_right (by decide : 0<2) c.depth
  have bound := Nat.pow_le_pow_left (by decide : 2≤4) H
  intro div
  have := Nat.le_of_dvd (by omega : 0<3*(2^H-5)) div
  omega

theorem sample (hi : 2≤k) (depth : 7≤H) (pos : 0<x) (d a B : ℕ) :
    ∃ n>B, n%3^d=a%3^d ∧ Meet n x ∧ ∃ u q, Ready n k u H q := by
  let L := 2^(3*k)
  let M := 2^(H+1)
  let u0 := inverse H^(2*k+2)*(2^H+5)+(B+4*4^H+8)*M
  have init : opens k u0 H := by
    have old := ((inverse_spec H).pow (2*k+2)).mul_right (2^H+5)
    rw [one_pow,one_mul,mul_pow,Nat.mul_assoc] at old
    have same : u0 ≡ inverse H^(2*k+2)*(2^H+5) [MOD M] :=
      Nat.add_modEq_left_iff.mpr (dvd_mul_left ..)
    exact (same.mul_left _).trans old
  have hM := Nat.le_mul_of_pos_right (B+4*4^H+8) (Nat.two_pow_pos (H+1))
  have low : B+4*4^H+8≤u0 := hM.trans (Nat.le_add_left ..)
  let n0 := L*u0-5
  have start : n0+5=L*u0 := Nat.sub_add_cancel
    (by have := Nat.le_mul_of_pos_left u0 (Nat.two_pow_pos (3*k));unfold L;omega)
  let h := 3*k+(H+1)
  let z := Nat.chineseRemainder (((by decide : Nat.Coprime 2 3).pow_left h).pow_right d) n0 a
  obtain ⟨j,big,_,join⟩ := Progression.meets_every_address pos h d z.val (B+n0+1)
  let y := z.val+2^h*3^d*j
  have large : B+n0<y := by
    have := Nat.le_mul_of_pos_left j (by positivity : 0<2^h*3^d)
    unfold y;omega
  have binary : y ≡ n0 [MOD 2^h] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) _)).trans z.property.1
  have trits : y ≡ a [MOD 3^d] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) _)).trans z.property.2
  obtain ⟨w,eq⟩ := (Nat.modEq_iff_exists_eq_add (by omega : n0≤y)).mp binary.symm
  let u := u0+M*w
  have same : u ≡ u0 [MOD M] := Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)
  have src : y+5=2^(3*k)*u := by
    rw [eq,Nat.add_right_comm,start,show 2^h=L*M from pow_add 2 _ _,Nat.mul_assoc,←Nat.mul_add]
  obtain ⟨q,c,odd⟩ := (open_iff hi src depth).mp ((same.mul_left _).trans init)
  exact ⟨y,by omega,trits,join,u,q,ready_above c odd (by unfold u;omega)⟩

theorem residual (hi : 2≤k) (depth : 7≤H) (d a B : ℕ) :
    CollatzTarget ↔ ∀ n>B, n%3^d=a%3^d → ∀ u q, Ready n k u H q → ReachesOne n := by
  constructor
  · exact fun all n high _ _ _ _ => all n (by omega)
  intro fn x pos
  obtain ⟨n,tall,tag,join,u,q,c⟩ := sample hi depth pos d a B
  exact join.reachesOne_iff.mp (fn n tall tag u q c)

end CollatzMarks.Climbs
