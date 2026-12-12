import CollatzMarks.LateHandoff

/-! Give the reverse path its own budget for odd updates, independently
of the forward search radius. Even steps on the reverse path are free. -/

namespace CollatzMarks.Reverse

/-- Count the odd updates in the first j ordinary steps from p. Following
the same path backwards undoes exactly this many odd updates. -/
def oddMoves (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => oddMoves p j + oddUpdate ((collatzStep^[j]) p)

private theorem forward_floor (n i : ℕ) : n ≤ 2^i * (collatzStep^[i]) n := by
  induction i with
  | zero => simp
  | succ i ih =>
    have step (x : ℕ) : x ≤ 2 * collatzStep x := by
      simp only [collatzStep,Nat.even_iff]
      split <;> omega
    rw [Function.iterate_succ_apply',pow_succ,Nat.mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (step _))

private theorem weighted_ceiling (p j : ℕ) :
    2^j * (collatzStep^[j]) p ≤ 2^(3 * oddMoves p j) * p := by
  induction j with
  | zero => simp [oddMoves]
  | succ j ih =>
    have step (x : ℕ) : 2 * collatzStep x ≤ 2^(3 * oddUpdate x) * x := by
      by_cases h : x%2 = 0
      · simp [collatzStep,oddUpdate,Nat.even_iff,h]; omega
      · simp [collatzStep,oddUpdate,Nat.even_iff,h]; omega
    let x := (collatzStep^[j]) p
    rw [Function.iterate_succ_apply',oddMoves, Nat.mul_add, pow_add 2 (3 * oddMoves p j)]
    calc
      _ = 2^j * (2 * collatzStep x) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ 2^j * (2^(3 * oddUpdate x) * x) := Nat.mul_le_mul_left _ (step _)
      _ = 2^(3 * oddUpdate x) * (2^j*x) := by ring
      _ ≤ 2^(3 * oddUpdate x) * (2^(3 * oddMoves p j)*p) := Nat.mul_le_mul_left _ ih
      _ = _ := by dsimp [x]; ring

/-- The number of halvings in a successful reverse path is constrained
even when the search imposes no budget on them. -/
theorem clock_lt {p n i j : ℕ} (hp : p < n)
    (hmeet : (collatzStep^[i]) n = (collatzStep^[j]) p) :
    j < i + 3 * oddMoves p j := by
  have lo := forward_floor n i
  rw [hmeet] at lo
  have lt : 2^j*n < 2^(i + 3 * oddMoves p j)*n := calc
    _ ≤ 2^j*(2^i*(collatzStep^[j]) p) := Nat.mul_le_mul_left _ lo
    _ = 2^i*(2^j*(collatzStep^[j]) p) := Nat.mul_left_comm _ _ _
    _ ≤ 2^i*(2^(3 * oddMoves p j)*p) := Nat.mul_le_mul_left _ (weighted_ceiling p j)
    _ = 2^(i + 3 * oddMoves p j)*p := by rw [pow_add,Nat.mul_assoc]
    _ < _ := Nat.mul_lt_mul_of_pos_left hp (Nat.two_pow_pos _)
  by_contra! h
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide : 0<2) h))) lt

/-- A test using an arbitrarily deep branch. After a possible long final
cut, the powers of three pay for reversing a block of one-cuts. -/
theorem ancestor_from_shift {n a r : ℕ} (ho : n%2=1)
    (hd : 3^(r+2) ∣ 2^a*n+1) (cost : 64*2^(a+r) < 3^(r+2)) :
    ∃ p < n, p%12=5 ∧ Visits p n := by
  obtain ⟨u,hu⟩ := hd
  have hpos : 0 < u := by
    by_contra! h
    have hz : u=0 := by omega
    rw [hz,Nat.mul_zero] at hu; omega
  let m := 2^(r+1)*(3*u)-1
  let z := 2*3^r*(3*u)-1
  have run : History 3 m (List.replicate r 1) z := ones_run r (3*u) (by omega)
  have hsum : m+1 = 2^(r+1)*(3*u) := Nat.sub_add_cancel
    (Nat.mul_pos (Nat.two_pow_pos _) (by omega : 0 < 3*u))
  have h3 : m%3=2 := by rw [show 2^(r+1)*(3*u) = 3*(2^(r+1)*u) by ring] at hsum; omega
  obtain ⟨p,t,hp,hm,hsize⟩ := bounded_ancestor_of_two_mod_three run.start_odd h3
  have hsmall : p+1 ≤ 64*2^r*u := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3)
    refine hsize.trans_eq ?_
    rw [hsum,pow_succ]; ring
  have hp' : 2^a*(p+1) < 2^a*n+1 := calc
    _ ≤ 2^a*(64*2^r*u) := Nat.mul_le_mul_left _ hsmall
    _ = 64*2^(a+r)*u := by rw [pow_add]; ring
    _ < 3^(r+2)*u := Nat.mul_lt_mul_of_pos_right cost hpos
    _ = _ := hu.symm
  have hpn : p+1 ≤ n := Nat.le_of_mul_le_mul_left (Nat.le_of_lt_succ hp') (Nat.two_pow_pos a)
  have hz : z+1=2*3^r*(3*u) := Nat.sub_add_cancel
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by omega : 0 < 3*u))
  have last : 3*z+1=2^(a+1)*n := by
    have eq : 3*(z+1) = 2*(2^a*n+1) := by rw [hz,hu,pow_add]; ring
    rw [pow_succ', Nat.mul_assoc]; omega
  have cut : History 3 z [a+1] n := .cons run.end_odd (by omega) last (.nil ho)
  exact ⟨p,hpn,hp,(show Visits p m from ⟨t,hm⟩).trans ⟨_,(run.append cut).ordinary⟩⟩

/-- A convenient sufficient exponent with a uniform margin. -/
theorem ancestor_of_power {n a : ℕ} (ho : n%2=1) (hd : 3^(2*a+8) ∣ 2^a*n+1) :
    ∃ p < n, p%12=5 ∧ Visits p n := by
  apply ancestor_from_shift (a:=a) (r:=2*a+6) ho hd
  calc 64*2^(a+(2*a+6)) = 4096 * 8^a := by
        rw [show a+(2*a+6)=6+3*a by omega,pow_add,pow_mul]; ring
       _ < 6561 * 9^a :=
        Nat.mul_lt_mul_of_lt_of_le (by decide) (Nat.pow_le_pow_left (by decide : 8≤9) a)
          (Nat.pow_pos (by decide : 0<9))
       _ = 3^(2*a+6+2) := by
        rw [show 2*a+6+2=8+2*a by omega,pow_add,pow_mul]; ring

end CollatzMarks.Reverse
