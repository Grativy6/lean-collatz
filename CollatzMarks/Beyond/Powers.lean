import CollatzMarks.Beyond.Six

/-! Powers of nine can select any desired high bits above 1
modulo eight. Each step of the proof lifts just one bit. -/
namespace CollatzMarks.Beyond
variable {x k d : ℕ}

theorem toggle (k : ℕ) : ∃ v, v%2=1 ∧ 3^(2^(k+1))=1+2^(k+3)*v := by
  induction k with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨v,odd,go⟩ := ih
    have div : 2∣2^(k+2)*v^2 :=
      dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero _)) _
    refine ⟨v+2^(k+2)*v^2,by omega,?_⟩
    rw [pow_succ 2 (k+1),pow_mul,go]
    ring

theorem aim (last : x%8=7) (k B : ℕ) :
    ∃ d>B, ∃ v, 3^d+6=x+2^(k+3)*v := by
  induction k with
  | zero =>
    let d := 2*(B+x+1)
    have high : x<3^d := lt_of_lt_of_le
      (by unfold d;omega : x<d)
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) d))
    have tag : 3^d+6 ≡ x [MOD 8] := by
      have eq := (show 3^2 ≡ 1 [MOD 8] by decide).pow (B+x+1)
      rw [one_pow,←pow_mul] at eq
      exact (eq.add_right 6).trans (show 1+6 ≡ x [MOD 8] from last.symm)
    exact ⟨d,by unfold d;omega,(Nat.modEq_iff_exists_eq_add (by omega : x≤3^d+6)).mp tag.symm⟩
  | succ k ih =>
    obtain ⟨d,above,v,go⟩ := ih
    by_cases even : v%2=0
    · refine ⟨d,above,v/2,?_⟩
      rw [go,show k+1+3=k+3+1 by omega,pow_succ 2 (k+3),Nat.mul_assoc,
        show 2*(v/2)=v by omega]
    obtain ⟨u,odd,eq⟩ := toggle k
    have par := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=d)).mul (Nat.odd_iff.mpr odd))
    have half : 2*((v+3^d*u)/2)=v+3^d*u := by omega
    refine ⟨d+2^(k+1),above.trans_le (Nat.le_add_right ..),(v+3^d*u)/2,?_⟩
    rw [pow_add 3 d,eq,show k+1+3=k+3+1 by omega,pow_succ 2 (k+3),Nat.mul_assoc,half]
    calc
      _ = 3^d+6+2^(k+3)*(3^d*u) := by ring
      _ = _ := by rw [go];ring

theorem aim_bits (last : x%8=7) (large : 3≤k) (B : ℕ) :
    ∃ d>B, 3^d+6 ≡ x [MOD 2^k] := by
  obtain ⟨e,above,v,go⟩ := aim last (k-3) B
  rw [Nat.sub_add_cancel large] at go
  exact ⟨e,above,by rw [go];exact Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)⟩

end CollatzMarks.Beyond
