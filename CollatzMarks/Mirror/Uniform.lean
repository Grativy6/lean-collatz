import CollatzMarks.Mirror.Bands

/-! A single bound on the accumulated subtraction errors of all finite
paths to four. The constant does not depend on either clock. -/
namespace CollatzMarks.Mirror
open Finset Sparse

private theorem retained (s : Finset ℕ) (ok : ∀ x ∈ s, 3≤x) :
    (1-∑ x ∈ s, charge x) * (∏ x ∈ s, (3*x:ℕ) : ℕ) ≤
      ((∏ x ∈ s, (3*x-1)) : ℕ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have big := ok x (mem_insert_self _ _)
    have enough : 1≤3*x := by omega
    have pay : charge x * ((3*x:ℕ):ℚ)=1 := by
      unfold charge
      push_cast
      exact one_div_mul_cancel (by positivity)
    have nonneg : 0≤∑ y ∈ s, charge y :=
      sum_nonneg fun y _ => by unfold charge; apply div_nonneg <;> positivity
    have step : (1-(charge x+∑ y ∈ s, charge y))*((3*x:ℕ):ℚ) ≤
        ((3*x-1:ℕ):ℚ)*(1-∑ y ∈ s, charge y) := by
      rw [Nat.cast_sub enough,Nat.cast_one]
      calc
        _ = (((3*x:ℕ):ℚ)-1)*(1-∑ y ∈ s, charge y)-(∑ y ∈ s, charge y)+
            (1-charge x*((3*x:ℕ):ℚ)) := by ring
        _ ≤ _ := by rw [pay,sub_self,add_zero];exact sub_le_self _ nonneg
    rw [sum_insert hx,prod_insert hx,prod_insert hx,Nat.cast_mul (3*x),Nat.cast_mul (3*x-1),←mul_assoc]
    refine (mul_le_mul_of_nonneg_right step (Nat.cast_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih fun y hy => ok y (mem_insert_of_mem hy))
      (Nat.cast_nonneg _)

private theorem high {a t : ℕ} (hit : (minusStep^[t]) a=4) {s : Finset ℕ}
    (ok : ∀ x∈s, 3≤x ∧ x%2=1 ∧ ∃ i<t, (minusStep^[i]) a=x)
    (lo : ∀ x∈s, 8192^51≤x) :
    ∏ x ∈ s, 3*x ≤ 2 * ∏ x ∈ s, (3*x-1) := by
  have small := (tail_of_bands (S:=s)
    (fun u sub => mirror_band hit u (fun x hx => ok x (sub hx))) 51 lo).trans
      (show (22000:ℚ)*(6561/8192)^51 ≤ 1/2 by norm_num)
  have le : (1/2:ℚ) ≤ 1 - ∑ x ∈ s, charge x :=
    (le_sub_comm).mpr (by rw [show (1:ℚ)-1/2=1/2 by norm_num];exact small)
  have bound := (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)).trans
    (retained s (fun x hx => (ok x hx).1))
  rw [one_div,inv_mul_le_iff₀ (by norm_num : (0:ℚ)<2)] at bound
  exact_mod_cast bound

private theorem low (s : Finset ℕ) (ok : ∀ x∈s, 3≤x ∧ x%2=1)
    (hi : ∀ x∈s, x<8192^51) :
    ∏ x ∈ s, 3*x ≤ 2^111 * ∏ x ∈ s, (3*x-1) := by
  have size : s.card≤8192^51 :=
    (card_le_card (show s ⊆ range (8192^51) from fun x h => mem_range.mpr (hi x h))).trans
      (card_range _).le
  have room : 2*s.card+1 ≤ (2^111)^6 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 size) 1).trans
      (by decide +kernel : 2*8192^51+1 ≤ (2^111)^6)
  apply (Nat.pow_le_pow_iff_left (by decide : 6≠0)).mp
  rw [mul_pow]
  exact (loss s ok).trans (Nat.mul_le_mul_right _ room)

/-- Compare with the factor depending on length in 'distortion'. This
coarse alternative is useful when the number of odd operations is unbounded. -/
theorem uniform_distortion {a t : ℕ} (hit : (minusStep^[t]) a=4) :
    3^(count a t)*a ≤ 2^112*(2^(t-count a t)*4) := by
  obtain ⟨s,ok,_,eq⟩ := accounting hit
  let p (x : ℕ) := x < 8192^51
  have u := low (s.filter p) (fun x hx => by
    have h := ok x (mem_filter.mp hx).1;exact ⟨h.1,h.2.1⟩) (fun _ hx => (mem_filter.mp hx).2)
  have v := high hit (s:=s.filter fun x => ¬p x) (fun x hx => ok x (mem_filter.mp hx).1)
    (fun _ hx => le_of_not_gt (mem_filter.mp hx).2)
  have bound : ∏ x ∈ s, 3*x ≤ 2^112 * ∏ x ∈ s, (3*x-1) := by
    have step := Nat.mul_le_mul u v
    rw [prod_filter_mul_prod_filter_not,mul_mul_mul_comm,prod_filter_mul_prod_filter_not,
      ←pow_succ] at step
    exact step
  have pos : 0 < ∏ x ∈ s, (3*x-1) := by
    apply Nat.pos_of_ne_zero
    apply prod_ne_zero_iff.mpr
    intro x hx
    have := (ok x hx).1
    omega
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [eq]
  exact (Nat.mul_le_mul_left _ bound).trans_eq (by ring)

end CollatzMarks.Mirror
