import CollatzMarks.Across.Reach

/-! Affine correctness of all three branches. Each odd inverse
reads the next free trit, with all higher digits unconstrained. -/
namespace CollatzMarks.Across
variable {s h f n y : ℕ}

def value (s y n : ℕ) := y+12*2^s*n

theorem digit3 (s y n : ℕ) : value s y n%3=y%3 := by unfold value; rw [Nat.mul_assoc]; omega
theorem digit12 (s y n : ℕ) : value s y n%12=y%12 := by unfold value; rw [Nat.mul_assoc]; omega

theorem even_prev (s y n : ℕ) : 2*value s y n=value (s+1) (2*y) n := by
  unfold value; rw [pow_succ]; ring

theorem odd_prev (s n : ℕ) (rem : y%3=2) :
    (2*value s y n-1)/3 = value (s+1) (branch s y (n%3)) (n/3) := by
  have eq : 2*value s y n =
      2*(y+12*2^s*(n%3))+3*(12*2^(s+1)*(n/3)) := by
    unfold value
    conv_lhs => arg 2; arg 2; arg 2; rw [←Nat.mod_add_div n 3]
    rw [pow_succ]; ring
  rw [eq,value,branch]
  have := Nat.zero_le (12*2^s*(n%3))
  omega

theorem sound (len : s+f=20) (cap : h ≤ 12) (y n : ℕ) :
    (search f s h y).read n=true ↔ Reach s h (value s y n) := by
  induction f generalizing s h y n with
  | zero =>
    rw [search,Tree.read]
    exact iff_of_false (by decide) (fun h => by have := (bounds h).2.1; omega)
  | succ f ih =>
    rw [search]
    split
    · next dead =>
      rw [Tree.read]
      exact iff_of_false (by decide) (fun h => (bounds h).1 ((digit3 ..).trans dead))
    split
    · next now =>
      rw [Tree.read]
      exact iff_of_true rfl (fresh ((digit12 ..).trans now.1) now.2 cap)
    next wait =>
      have no : ¬(value s y n%12=5 ∧ 2^s < 3^h) := by rw [digit12]; exact wait
      split
      · next stop =>
        rw [Tree.read]
        refine iff_of_false (by decide) ?_
        rcases stop with rfl|high
        · exact exhausted no
        exact fun h => high.not_ge (bounds h).2.2
      next move =>
        rw [step no,digit3]
        nth_rw 1 [even_prev]
        have nextLen : s+1+f=20 := by omega
        by_cases rem : y%3=2
        · simp only [if_true,rem,true_and,Tree.both,Bool.or_eq_true,ih nextLen cap,Tree.split,
            odd_prev s n rem]
          have more : h+1 ≤ 12 := by omega
          have tag : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
          rcases tag with a|a|a <;> rw [a] <;> exact or_congr Iff.rfl (ih nextLen more _ _)
        simp only [if_false,rem,false_and,or_false,ih nextLen cap]

theorem answer (n : ℕ) : root.read n=true ↔ Direct (5+12*n) 12 :=
  (sound (by decide : 0+20=20) (by decide : 0 ≤ 12) 5 n).trans (reach_root (by unfold value; omega))

end CollatzMarks.Across
