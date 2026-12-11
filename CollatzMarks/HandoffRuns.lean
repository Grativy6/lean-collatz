import CollatzMarks.Handoff
import CollatzMarks.BlockDescent
import CollatzMarks.Starts

/-! After three consecutive one-cuts, an ensuing long run of halvings
has a fixed phase modulo 81. Its cost depends on the number of one-cuts. -/
namespace CollatzMarks.Handoff

/-- The shifted balance for a run of one-cuts followed by a measured
partial halving block. The final value can be even. -/
theorem run_balance {x z y R J : ℕ} (h : History 3 x (List.replicate R 1) z)
    (hc : 3*z+1 = 2^J*y) :
    2^(R+J)*y + 2^(R+1) = 3^(R+1)*(x+1) := by
  calc
    _ = 2^R*(2^J*y + 2) := by rw [pow_add,pow_succ]; ring
    _ = 3*(2^R*(z+1)) := by rw [← hc]; ring
    _ = _ := by rw [h.ones_balance,pow_succ]; ring

/-- Exactly the halvings numbered 26 modulo 54 visit four modulo 81
in the next odd update after at least three consecutive one-cuts. -/
theorem run_return_phase {x z y R J : ℕ} (h : History 3 x (List.replicate R 1) z)
    (hr : 3 ≤ R) (hc : 3*z+1 = 2^J*y) : y % 81 = 4 ↔ J % 54 = 26 := by
  obtain ⟨u,_,_,hz⟩ := h.ones_parameters
  obtain ⟨v,hv⟩ : 27 ∣ 3^R := pow_dvd_pow 3 hr
  have he : 2^J*y + 2 = 81*(2*v*u) := by
    calc
      _ = 3*(z+1) := by rw [← hc]; ring
      _ = _ := by rw [hz,hv]; ring
  have hm : (2^J*y)%81=79 := by omega
  have hp := two_pow_mod_81 J
  have hx : 2^(J%54)*(y%81) ≡ 2^J*y [MOD 81] := hp.symm.mul (by
    change (y%81)%81=y%81; rw [Nat.mod_mod])
  have table : ∀ i : Fin 54, ∀ a : Fin 81,
      (2^i.val*a.val)%81=79 → (a.val=4 ↔ i.val=26) := by decide +kernel
  exact table ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
    ((show (2^(J%54)*(y%81))%81 = (2^J*y)%81 from hx).trans hm)

private theorem paid_cut {x z y R J : ℕ} (h : History 3 x (List.replicate R 1) z)
    (hc : 3*z+1 = 2^J*y) (pay : 2*3^(R+1)+2^J ≤ 2 * 2^(R+J)) : y < x := by
  obtain ⟨u,hu,hx,hz⟩ := h.ones_parameters
  have left : 2^J*y+2 = 2*3^(R+1)*u := by
    calc _ = 3*(z+1) := by rw [← hc]; ring
         _ = _ := by rw [hz,pow_succ]; ring
  have right : 2^J*x+2^J = 2*2^(R+J)*u := by
    calc _ = 2^J*(x+1) := by ring
         _ = _ := by rw [hx,pow_add,pow_succ]; ring
  have H := Nat.mul_le_mul_right u pay
  rw [Nat.add_mul, ← left, ← right] at H
  have hU : 2^J ≤ 2^J*u := Nat.le_mul_of_pos_right _ hu
  exact Nat.lt_of_mul_lt_mul_left (by omega : 2^J*y < 2^J*x)

private theorem unpaid_cut {x z y R J : ℕ} (h : History 3 x (List.replicate R 1) z)
    (hc : 3*z+1 = 2^J*y) (hj : 2 ≤ J) (loss : 2^(R+J) ≤ 3^(R+1)) : x < y := by
  have eq := run_balance h hc
  have hh := Nat.mul_le_mul_right (x+1) loss
  rw [Nat.mul_succ, ← eq] at hh
  have hpow : 2^(R+1) < 2^(R+J) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact Nat.lt_of_mul_lt_mul_left (by omega : 2^(R+J)*x < 2^(R+J)*y)

/-- At the 26th halving, the sign changes between 41 and 42 one-cuts.
This compares ordinary values, uniformly over all realizations of the word. -/
theorem twenty_six_direction {x z y R : ℕ} (h : History 3 x (List.replicate R 1) z)
    (hc : 3*z+1 = 2^26*y) : (R ≤ 41 → y < x) ∧ (42 ≤ R → x < y) := by
  constructor
  · intro hr
    have tab : ∀ i : Fin 42, 2*3^(i.val+1)+2^26 ≤ 2*2^(i.val+26) := by decide +kernel
    exact paid_cut h hc (tab ⟨R,by omega⟩)
  · intro hr
    obtain ⟨d,hd⟩ : ∃ d, R=42+d := ⟨R-42,by omega⟩
    have hsmall : 2^(R+26) ≤ 3^(R+1) := calc
      _ = 2^68*2^d := by rw [hd,show 42+d+26=68+d by omega,pow_add]
      _ ≤ 3^43*3^d := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide : 2≤3) d)
      _ = _ := by rw [hd,show 42+d+1=43+d by omega,pow_add]
    exact unpaid_cut h hc (by decide) hsmall

private theorem run_time {x z R : ℕ} (h : History 3 x (List.replicate R 1) z) :
    (collatzStep^[2*R]) x = z := by
  simpa [List.sum_replicate_nat, two_mul] using h.ordinary

/-- Given a later observed run, the phase locates the smaller member and
both ordinary clocks. The smaller member needs exactly ten steps here. -/
theorem run_handoff {q t x z y R J : ℕ} (visit : (collatzStep^[t]) (5+108*q) = x)
    (h : History 3 x (List.replicate R 1) z) (hr : 3 ≤ R)
    (hc : 3*z+1 = 2^J*y) (phase : J%54=26) (drop : y < 4+81*q) :
    let r := y/81
    r < q ∧ (collatzStep^[J+1+2*R+t]) (5+108*q) = y ∧
      (collatzStep^[10]) (17+384*r) = y := by
  have hm := (run_return_phase h hr hc).mpr phase
  have hdiv := Nat.mod_add_div y 81
  have he : 4+81*(y/81)=y := by omega
  have hz := h.end_odd
  have hs : collatzStep z = 3*z+1 := by simp [collatzStep, Nat.even_iff, show z%2≠0 by omega]
  refine ⟨by omega,?_,(Progression.seventeen_after_ten _).trans he⟩
  rw [Function.iterate_add_apply,visit,Function.iterate_add_apply,run_time h,
    Function.iterate_succ_apply,hs,hc,halve_pow]

/-- One explicit adaptive halving position. The exact comparison in
`run_balance` can accept earlier positions as well. -/
def sufficientHalvings (r : ℕ) := 26 + 54*((r+30)/54)

theorem sufficient_halvings_drop {x z y R : ℕ} (h : History 3 x (List.replicate R 1) z)
    (hc : 3*z+1 = 2^(sufficientHalvings R)*y) : y < x := by
  let J := sufficientHalvings R
  have hj : R+3 ≤ J := by dsimp [J,sufficientHalvings]; omega
  have hb : 2*3^(R+1) ≤ 2^(R+J) := calc
    _ ≤ 2*4^(R+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3≤4) _)
    _ = 2^(2*R+3) := by rw [show 4=2^2 by decide,← pow_mul,show 2*R+3=2*(R+1)+1 by omega,pow_succ]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have hfloor : 2^J ≤ 2^(R+J) := Nat.pow_le_pow_right (by decide) (by omega)
  exact paid_cut h hc (by change 2*3^(R+1)+2^J ≤ 2*2^(R+J); omega)

end CollatzMarks.Handoff
