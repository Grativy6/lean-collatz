import CollatzMarks.Allowance.Twins

/-! The 250th binary digit is necessary at every reachable reading,
even if the receiver stores an arbitrarily accurate odd modulus too. -/
namespace CollatzMarks.Allowance
open ClockGap First158
variable {k t r u m : ℕ}

def domain (k t : ℕ) := t%2^237 = index%2^237 ∧ 3^k ∣ 32*t+3

theorem populated (k : ℕ) : ∃ t, domain k t := by
  obtain ⟨t,s⟩ := Side.choose_both 158 k
  exact ⟨t,(short_class _).mp (restrict s (by decide : 79 ≤ Side.width 158)),s.2⟩

theorem answer (scope : domain k t) :
    Side.By t (6+k) 415 ↔ t%2^238=index := by
  rw [verdict scope.1 (tag scope.2) le_rfl]
  simp

theorem same_answer (a : domain k t) (b : domain k u)
    (eq : Side.home t ≡ Side.home u [MOD 2^250]) :
    Side.By t (6+k) 415 ↔ Side.By u (6+k) 415 := by
  have raw := eq.add_left_cancel' 852989
  change 8957952*t ≡ 8957952*u [MOD 2^250] at raw
  have co : Nat.Coprime (2^238) 2187 := (by decide : Nat.Coprime 2 2187).pow_left _
  rw [show (8957952:ℕ)=2^12*2187 by decide,Nat.mul_assoc,Nat.mul_assoc,
    show 250=12+238 by decide,pow_add] at raw
  have same : t%2^238=u%2^238 := (Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos 12).ne' raw
    ).cancel_left_of_coprime co
  rw [answer a,answer b,same]

private theorem remove_twos (miss : ¬2^(r+1) ∣ m) :
    ∃ w, Odd w ∧ m ∣ 2^r*w := by
  induction r generalizing m with
  | zero =>
    rw [pow_one] at miss
    exact ⟨m,Nat.odd_iff.mpr (by omega),dvd_mul_left ..⟩
  | succ r ih =>
    by_cases dv : 2 ∣ m
    · obtain ⟨v,rfl⟩ := dv
      have low : ¬2^(r+1) ∣ v := fun h => miss (by rw [pow_succ']; exact Nat.mul_dvd_mul_left _ h)
      obtain ⟨w,odd,yes⟩ := ih low
      exact ⟨w,odd,by rw [pow_succ',Nat.mul_assoc]; exact Nat.mul_dvd_mul_left _ yes⟩
    exact ⟨m,Nat.odd_iff.mpr (by omega),dvd_mul_left ..⟩

private theorem flip (bits : t%2^237=index%2^237) (odd : Odd u) :
    (t+2^237*u)%2^238=index ↔ t%2^238≠index := by
  have mid : t%2^238= t%2^237 + 2^237*(t/2^237%2) := by
    rw [show 238=237+1 by decide,pow_succ 2 237,Nat.mod_mul]
  have moved : (t+2^237*u)%2^238=t%2^237+2^237*((t/2^237+u)%2) := by
    rw [show 238=237+1 by decide,pow_succ 2 237,Nat.mod_mul,Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  have eq : index=index%2^237+2^237*1 := by decide +kernel
  rw [moved,mid,bits]
  conv_lhs => rhs; rw [eq]
  conv_rhs => rhs; rw [eq]
  simp only [Nat.add_right_inj,Nat.mul_right_inj (Nat.two_pow_pos 237).ne']
  rw [Nat.odd_iff] at odd
  omega

theorem collide (miss : ¬2^250 ∣ m) (scope : domain k t) (floor : ℕ) :
    ∃ u, floor < u ∧ domain k u ∧ Side.home u ≡ Side.home t [MOD m] ∧
      (Side.By u (6+k) 415 ↔ ¬Side.By t (6+k) 415) := by
  obtain ⟨w,odd,share⟩ := remove_twos (r:=249) miss
  let z := w*3^k*(2*floor+1)
  have oz : Odd z := (odd.mul ((by decide : Odd (3:ℕ)).pow)).mul ⟨floor,rfl⟩
  have big : floor < t+2^237*z := by
    have pos : 0 < w := by rw [Nat.odd_iff] at odd; omega
    have bound : 2*floor+1 ≤ z := Nat.le_mul_of_pos_left _ (by positivity)
    have := Nat.le_mul_of_pos_left z (Nat.two_pow_pos 237)
    omega
  have same : t+2^237*z ≡ t [MOD 3^k] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _)
  have other : domain k (t+2^237*z) :=
    ⟨by rw [Nat.add_mul_mod_self_left]; exact scope.1,
      Nat.modEq_zero_iff_dvd.mp (((same.mul_left 32).add_right 3).trans
        (Nat.modEq_zero_iff_dvd.mpr scope.2))⟩
  refine ⟨_,big,other,?_,by rw [answer other,answer scope]; exact flip scope.1 oz⟩
  rw [show Side.home (t+2^237*z) = Side.home t + (2^249*w)*(2187*3^k*(2*floor+1)) by
    unfold Side.home z; ring]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left share _)

def Decides (k m : ℕ) := ∀ t u, domain k t → domain k u →
  Side.home t ≡ Side.home u [MOD m] → (Side.By t (6+k) 415 ↔ Side.By u (6+k) 415)

theorem exact_modulus (k m : ℕ) : Decides k m ↔ 2^250 ∣ m := by
  constructor
  · intro ok
    by_contra miss
    obtain ⟨t,scope⟩ := populated k
    obtain ⟨u,_,other,same,opp⟩ := collide miss scope 0
    exact iff_not_self ((ok u t other scope same).symm.trans opp)
  exact fun full _ _ a b eq => same_answer a b (eq.of_dvd full)

end CollatzMarks.Allowance
