import CollatzMarks.MinusFive.Window

/-! The whole table occurs at powers of three. The visitor may
spend floor(log base three of n) extra odd moves in these examples. -/
namespace CollatzMarks.MinusFive
open Beyond
variable {k r : ℕ}

theorem power_sample (pos : 0<k) (odd : r%2=1) (small : r<8) (B : ℕ) :
    ∃ d>B, ∃ u, 3^d+5=2^(3*k)*u ∧ u%8=r ∧
      Reads (3^d) k (Nat.log 3 (3^d)) (time k r) := by
  let M := 2^(3*k)
  have div : 8∣M := pow_dvd_pow 2 (by omega : 3≤3*k)
  have a : 8∣M*r := dvd_mul_of_dvd_left div _
  have lo : 8≤M*r := Nat.le_of_dvd (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) a
  let x := M*r-5
  obtain ⟨z,above,eq⟩ := aim_bits (by unfold x;omega : (3*x+6)%8=7)
    (by omega : 3≤3*k+3) (B+1)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  rw [pow_succ' 3] at eq
  have mark := (eq.add_right_cancel' 6).cancel_left_of_coprime
    ((by decide : Nat.Coprime 2 3).pow_left (3*k+3))
  have xsmall : x<2^(3*k+3) := by
    rw [pow_add]
    have := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos (3*k))
    change M*r-5<M*8
    change M*r<M*8 at this
    omega
  have rep : 3^d%2^(3*k+3)=x :=
    (show _=x%_ from mark).trans (Nat.mod_eq_of_lt xsmall)
  obtain ⟨b,h⟩ := (Nat.modEq_iff_exists_eq_add (show x≤3^d from
    rep ▸ Nat.mod_le (3^d) (2^(3*k+3)))).mp mark.symm
  have start : 3^d+5=2^(3*k)*(r+8*b) := by
    rw [h,pow_add,Nat.mul_assoc,Nat.mul_add]
    change M*r-5+M*(8*b)+5=M*r+M*(8*b)
    omega
  have rem : (r+8*b)%8=r := by omega
  refine ⟨d,by omega,r+8*b,start,rem,?_⟩
  have time_eq : time k (r+8*b)=time k r := by unfold time;split_ifs <;> first | rfl | omega
  rw [←time_eq,Nat.log_pow (by decide : 1<3)]
  exact exact_time pos start (by omega) (by rw [Nat.mod_self];omega)

theorem through_137 : Clear (2^81-5) 0 137 :=
  survives (k:=27) (u:=1) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

end CollatzMarks.MinusFive
