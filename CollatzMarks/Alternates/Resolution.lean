import CollatzMarks.Alternates.Screen

/-! Resolution measured in low ternary digits of the quotient.
A fixed binary suffix may be supplied as well. -/
namespace CollatzMarks.Alternates

inductive Question where
  | plain
  | unit
  | marked
  deriving DecidableEq

def digits : Question → ℕ
  | .plain => 41
  | .unit => 42
  | .marked => 44

def claim (Q : Question) (q : ℕ) := match Q with
  | .plain => ∃ p j, Can q p j
  | .unit => ∃ p j, Can q p j ∧ p%3≠0
  | .marked => ∃ p j, Marked q p j

theorem same_row {q t : ℕ} (h : q%3=t%3) : row q=row t := by unfold row;rw [h]

private theorem same_test {q t : ℕ} (m : Bool) (h : q ≡ t [MOD modulus m]) :
    fits m q ↔ fits m t := by
  have eq := same_row (show q%3=t%3 from h.of_dvd (by cases m <;> decide +kernel : 3∣modulus m))
  unfold fits
  rw [eq,show q%modulus m=t%modulus m from h]

theorem stable {q t : ℕ} {Q : Question} (h : q ≡ t [MOD 3^(digits Q)]) :
    claim Q q ↔ claim Q t := by
  cases Q with
  | plain => rw [claim,claim,(decision q).1,(decision t).1];exact same_test false h
  | marked => rw [claim,claim,(decision q).2,(decision t).2];exact same_test true h
  | unit =>
    have low : q ≡ t [MOD 3^41] := h.of_dvd (by decide +kernel : 3^41∣3^42)
    have first := same_test false low
    have digit : q/3^41%3=t/3^41%3 := by
      rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self t]
      exact congrArg (· / 3^41) (show q%(3^41*3)=t%(3^41*3) from h)
    have r := same_row (show q%3=t%3 from low.of_dvd (by decide : 3∣3^41))
    rw [claim,claim,←save_iff,←save_iff,saves,saves,first,r]
    have x : q/3^41%27 ≡ t/3^41%27 [MOD 3] := by
      unfold Nat.ModEq
      rw [Nat.mod_mod_of_dvd _ (by decide : 3∣27),Nat.mod_mod_of_dvd _ (by decide : 3∣27),digit]
    have eq := (x.mul_left 2).add_right (ordinaryBase (row t))
    unfold usable nextThree
    rw [show (2*(q/3^41%27)+ordinaryBase (row t))%3=
       (2*(t/3^41%27)+ordinaryBase (row t))%3 from eq]

private theorem cop (b : ℕ) : ¬3∣2^b := by
  intro dv
  have h := Nat.dvd_gcd (dvd_refl 3) dv
  rw [((by decide : Nat.Coprime 3 2).pow_right b).gcd_eq_one] at h
  omega

theorem lost {q : ℕ} {m : Bool} (yes : fits m q) (bits : ℕ) :
    let e := if m then 43 else 40
    ¬fits m (q+3^e*2^bits) := by
  intro e no
  have high : modulus m = 3^e*3 := by unfold e;cases m <;> decide +kernel
  have pos : 0<e := by unfold e;split <;> decide
  have co : q ≡ q+3^e*2^bits [MOD 3] := Nat.left_modEq_add_iff.mpr
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  have fine : q ≡ q+3^e*2^bits [MOD modulus m] :=
    yes.trans ((congrArg (startCode m) (same_row co)).trans no.symm)
  rw [high,Nat.left_modEq_add_iff] at fine
  have dv := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<3^e) fine
  exact cop bits dv

private theorem overlap (q i b : ℕ) :
    q%2^b=(q+3^i*2^b)%2^b ∧ q%3^i=(q+3^i*2^b)%3^i := by
  simp [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_right]

theorem separated (Q : Question) (b : ℕ) :
    ∃ q t, q%2^b=t%2^b ∧ q%(3^(digits Q-1))=t%(3^(digits Q-1)) ∧
      claim Q q ∧ ¬claim Q t := by
  cases Q with
  | plain =>
    let q := indexAt .one 0
    have ok : fits false q := (classify .one 0).1
    have eq := overlap q 40 b
    exact ⟨q,q+3^40*2^b,eq.1,eq.2,(decision _).1.mpr ok,mt (decision _).1.mp (lost ok b)⟩
  | marked =>
    let q := indexAt .one 25
    have ok : fits true q := (classify .one 25).2.2.mpr rfl
    have eq := overlap q 43 b
    exact ⟨q,q+3^43*2^b,eq.1,eq.2,(decision _).2.mpr ok,mt (decision _).2.mp (lost ok b)⟩
  | unit =>
    let q := code .one+3^41*2^b
    have eq := overlap (code .one) 41 b
    have dv : 2^b%3≠0 := by
      intro zero
      have h := Nat.dvd_of_mod_eq_zero zero
      exact cop b h
    have yes : saves q := by
      have ok := (profile (show 2^b%27<27 from Nat.mod_lt _ (by decide)) (2^b/27)).2.2.1.mpr (by omega)
      unfold sub at ok
      rw [Nat.mod_add_div] at ok
      exact ok
    have no : ¬saves (code .one) := by
      have e := (profile (show 0<27 by decide) 0).2.2.1
      exact mt e.mp (by decide)
    exact ⟨q,code .one,eq.1.symm,eq.2.symm,(save_iff _).mp yes,mt (save_iff _).mpr no⟩

end CollatzMarks.Alternates
