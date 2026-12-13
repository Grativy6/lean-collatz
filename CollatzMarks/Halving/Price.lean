import CollatzMarks.Halving.Shift

/-! Sharp among arbitrary positive moduli. A single exit bit
works over all second lengths where no one fixed modulus can. -/
namespace CollatzMarks.Halving
open IntervalMap PairArrival Second Entrance ExitBudget Reverse
variable {n s m : ℕ}

theorem aligned_above (live : 2≤s) (B : ℕ) : ∃ n>B, Aligned n s := by
  obtain ⟨x,big,t,tag,_,run,stop⟩ :=
    prescribed (by decide : 0<1) (by decide : 2≤7) (by omega : 1≤s)
      9 12301 (max B (2^13*3^9))
  exact ⟨x,by omega,⟨t,by decide,by omega,run,stop⟩,live,by omega,tag⟩

theorem Aligned.twin (a : Aligned n s) (loss : ¬2^(s+10)∣m) (B : ℕ) :
    ∃ y>B, Aligned y s ∧ y ≡ n [MOD m] ∧ (Extra y 7 s 9 ↔ ¬Extra n 7 s 9) := by
  have nz : m≠0 := by rintro rfl;exact loss (dvd_zero _)
  obtain ⟨k,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have short : k≤s+9 := by
    by_contra! gt
    apply loss
    rw [eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 gt) _
  let j := u*(2*B+1)
  have oj : Odd j := odd.mul ⟨B,rfl⟩
  have inc : m∣2^(s+9)*3^9*j := by
    rw [eq]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (pow_dvd_pow 2 short) _) (dvd_mul_right ..)
  have large : B<2^(s+9)*3^9*j := by
    have : 0<u := by rw [Nat.odd_iff] at odd;omega
    have bound : 2*B+1≤j := Nat.le_mul_of_pos_left _ this
    have := Nat.le_mul_of_pos_left j (by positivity : 0<2^(s+9)*3^9)
    omega
  exact ⟨_,lt_of_lt_of_le large (Nat.le_add_left ..),(a.shift j).1,
    Nat.add_modEq_left_iff.mpr inc,a.flip oj⟩

def Reads (s m B : ℕ) := ∀ x y, B≤x → B≤y → Aligned x s → Aligned y s →
  x ≡ y [MOD m] → (Extra x 7 s 9 ↔ Extra y 7 s 9)

theorem exact_price (live : 2≤s) (m B : ℕ) : Reads s m B ↔ 2^(s+10)∣m := by
  constructor
  · intro read
    by_contra loss
    obtain ⟨x,large,a⟩ := aligned_above live B
    obtain ⟨y,big,b,same,opposite⟩ := a.twin loss B
    have iff := read y x big.le large.le b a same
    exact (iff_not_self (iff.symm.trans opposite))
  intro cover x y _ _ a b same
  rw [a.switch,b.switch]
  exact a.stage.stable b.stage (same.of_dvd (by rwa [show 7+(s+3)=s+10 by omega]))

theorem no_fixed (pos : 0<m) (B : ℕ) : ¬∀ s≥2, Reads s m B := by
  intro all
  have small := Nat.le_of_dvd pos ((exact_price (by omega : 2≤m+2) m B).mp
    (all _ (by omega)))
  have : m+2+10<2^(m+2+10) := Nat.lt_two_pow_self
  omega

end CollatzMarks.Halving
