import CollatzMarks.Mixed.OrdinaryGap

/-! Earlier starts with the same odd core are the integer divisions
by powers of two through that core. Greater divisions begin below
the core and are ruled out by a magnitude comparison. -/
namespace CollatzMarks.Spectrum
open private settle from CollatzMarks.Mixed.OrdinaryGap
variable {u r t i j k h : ℕ}

theorem below_core (pos : 0<u) (far : 20*(t+2)≤r) (small : k<u)
    (hi : i≤2*r+t) (hj : j≤t) :
    (collatzStep^[i]) (start u r) ≠ (collatzStep^[j]) k := by
  intro eq
  obtain ⟨a,ha,first⟩ := settle (n:=start u r) (r:=r) (t:=t) ⟨u,start_eq pos _⟩ hi
  obtain ⟨b,hb,last⟩ := settle (n:=k) (r:=0) (t:=t) (by simp) (by omega : j≤2*0+t)
  rw [eq] at first
  have same : value u r (t+2) a=value (k+1) 0 (t+2) b := by
    rw [value,value,first,show start (k+1) 0=k by simp [start],last]
  have less : 3^(0+(t+2))<2^r := by
    rw [Nat.zero_add]
    calc
      _ < (2^20)^(t+2) := Nat.pow_lt_pow_left (by decide : 3<2^20) (by omega)
      _ = _ := (pow_mul (2:ℕ) 20 (t+2)).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0<2) far
  have wrong : 3^(0+(t+2))*(k+1)<2^r*u :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ small) (Nat.mul_lt_mul_of_pos_right less pos)
  exact wrong.not_ge ((bounds (i:=a) (r:=r) (t:=t+2) pos (by omega)).1.trans
    (same.le.trans (bounds (i:=b) (r:=0) (t:=t+2) (Nat.succ_pos k) (by omega)).2))

def Miss (u r budget : ℕ) :=
  ∀ h>0, ∀ i≤2*r+budget, ∀ j≤2*(r-h)+budget,
    (collatzStep^[i]) (start u r) ≠ (collatzStep^[j]) (start u r/2^h)

/-- No fixed extra time suffices across the family, even if the
search can try every integer power-of-two division and can choose
the two stopping times independently. -/
theorem all_divisions (odd : u%2=1) (budget m : ℕ) (far : 20*(budget+2)≤m) :
    ∃ r, m≤r ∧ r≤m+7*(budget+2) ∧ exitValue u r%4=2 ∧ Miss u r budget := by
  obtain ⟨r,lo,hi,side,no⟩ := ordinary odd budget m far
  refine ⟨r,lo,hi,side,?_⟩
  intro h positive i left j right
  have pos : 0<u := by omega
  by_cases le : h≤r
  · have slim := drop_bits (k:=r-h) (r:=r) pos (by omega)
    rw [show r-(r-h)=h by omega] at slim
    rw [slim]
    exact no _ (by omega) i left j right
  have tiny : start u r/2^h<u := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [Nat.mul_comm]
    exact lt_of_lt_of_le (by have := start_eq pos r;omega : start u r<2^r*u)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))
  exact below_core pos (far.trans lo) tiny left (by omega)

end CollatzMarks.Spectrum
