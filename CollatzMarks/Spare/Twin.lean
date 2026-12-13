import CollatzMarks.Spare.Keep

/-! A spare route matters precisely where the earlier answer
was negative. Build indistinguishable inputs above any floor. -/
namespace CollatzMarks.Spare
open Halving Entrance
variable {n r s d m : ℕ}

theorem twin (q : Stage n r s) (loss : ¬2^(r+(s+3))∣m) (d B : ℕ) :
    ∃ y>B, Stage y r s ∧ y ≡ n [MOD m] ∧ y ≡ n [MOD 3^d] ∧
      (Double y r s ↔ ¬Double n r s) := by
  have nz : m≠0 := by rintro rfl;exact loss (dvd_zero _)
  obtain ⟨k,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have short : k≤r+(s+2) := by
    by_contra! far
    exact loss (by rw [eq];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _)
  let j := 3^d*(u*(2*B+1))
  have oj : Odd j := ((by decide : Odd (3:ℕ)).pow (n:=d)).mul (odd.mul ⟨B,rfl⟩)
  have inc : m∣2^(r+(s+2))*j := by
    rw [eq]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 short)
      (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
  have big : B<2^(r+(s+2))*j := by
    have : 0<u := by rw [Nat.odd_iff] at odd;omega
    have bound : 2*B+1≤j := (Nat.le_mul_of_pos_left _ this).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0<3^d))
    have := Nat.le_mul_of_pos_left j (Nat.two_pow_pos (r+(s+2)))
    omega
  obtain ⟨t,top⟩ := q.shift j
  refine ⟨_,lt_of_lt_of_le big (Nat.le_add_left ..),t,Nat.add_modEq_left_iff.mpr inc,
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right (dvd_mul_right ..) _),?_⟩
  rw [Double,Double,top]
  have := q.pair.2.1
  have co := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=r+s)).mul oj)
  omega

def Split (n r s d m : ℕ) :=
  ∃ y>n, Stage y r s ∧ y ≡ n [MOD m] ∧ y ≡ n [MOD 3^d] ∧
    (Extra y r s d ↔ ¬Extra n r s d)

theorem sensitive (q : Stage n r s) (large : 6^d<n) (m : ℕ) :
    Split n r s d m ↔ ¬Prior n r s d ∧ Ready n r s d ∧ ¬2^(r+(s+3))∣m := by
  constructor
  · rintro ⟨y,big,t,same,tag,flip⟩
    have h : Same y r s n r s d := .inl ⟨rfl,rfl⟩
    rw [view t,prior t q (large.trans big) large h tag,
      ready t q (large.trans big) large h tag,view q] at flip
    have old : ¬Prior n r s d := fun yes => flip.mp (.inl yes) (.inl yes)
    rw [or_iff_right old,or_iff_right old] at flip
    refine ⟨old,?_,?_⟩
    · by_contra no
      exact no (flip.mpr fun hit => no hit.2).2
    intro power
    rw [t.stable q (same.of_dvd power)] at flip
    exact iff_not_self flip
  rintro ⟨no,way,loss⟩
  obtain ⟨y,big,t,same,tag,flip⟩ := twin q loss d n
  have h : Same y r s n r s d := .inl ⟨rfl,rfl⟩
  refine ⟨y,big,t,same,tag,?_⟩
  rw [view t,prior t q (large.trans big) large h tag,ready t q (large.trans big) large h tag,
    view q,or_iff_right no,or_iff_right no,and_iff_left way,and_iff_left way,flip]

theorem any_price (d B : ℕ) (pos : 0<m) :
    ∃ s≥2, ∃ n>B, 6^d<n ∧ Stage n 2 s ∧ 3^d∣n ∧ Split n 2 s d m := by
  let s := m+2
  have live : 2≤s := by unfold s;omega
  have loss : ¬2^(2+(s+3))∣m := by
    intro div
    have := Nat.le_of_dvd pos div
    have bound : 2+(s+3)<2^(2+(s+3)) := Nat.lt_two_pow_self
    unfold s at *;omega
  obtain ⟨n,big,turn,tag,_,run,stop⟩ :=
    Second.prescribed (by decide : 0<1) le_rfl (by omega : 1≤s) d 0 (max B (6^d))
  have q : Stage n 2 s := ⟨turn,le_rfl,by omega,run,stop⟩
  have div := Nat.modEq_zero_iff_dvd.mp tag
  have no := Second.silent turn le_rfl (show n%3^d≤1 by rw [Nat.mod_eq_zero_of_dvd div];omega)
  exact ⟨s,live,n,by omega,by omega,q,div,(sensitive q (by omega : 6^d<n) m).mpr
    ⟨not_or.mpr ⟨no,by omega⟩,.inr (.inl (by decide)),loss⟩⟩

end CollatzMarks.Spare
