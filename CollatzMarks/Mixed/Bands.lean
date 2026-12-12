import CollatzMarks.Mixed.Sharp

/-! An integer path may hit the top of a higher band without ever
supplying the alleged shortcut. The old test rejects this example. -/
namespace CollatzMarks.Mixed
open AfterTurn
open private profile_end from CollatzMarks.Window
open private stopped from CollatzMarks.AfterTurn.Finite

/-- Six intervals suffice for the small starting values in this proof.
The exceptional point 142550 is the last integer of the second band. -/
def outside (y : ℕ) : Bool :=
  decide (y<47516 ∨ y=142550 ∨
    47517≤y ∧ y<3*47516 ∨
    3*47517≤y ∧ y<3^2*47516 ∨
    3^2*47517≤y ∧ y<3^3*47516 ∨
    3^3*47517≤y ∧ y<3^4*47516 ∨
    3^4*47517≤y ∧ y<3^5*47516 ∨
    3^5*47517≤y ∧ y<3^6*47516)

theorem excluded {e y : ℕ} (yes : outside y=true)
    (lo : 3^e*47516≤y) (hi : y+1≤3^e*47517) (top : y+1=3^e*47517 → e=0) : False := by
  rw [outside,decide_eq_true_eq] at yes
  norm_num at yes
  have le : e<6 := by
    by_contra! huge
    have limit := Nat.mul_le_mul_right 47516 (Nat.pow_le_pow_right (by decide : 0<3) huge)
    norm_num at limit
    omega
  interval_cases e <;> norm_num at lo hi top <;> omega

/-- Only the segment down to the first smaller start needs to be traversed. -/
def segment (x : ℕ) : ℕ → ℕ → Bool
  | 0,y => decide (y<x)
  | h+1,y => decide (y<x) || (outside y && segment x h (shortcut y))

def checked := (List.range 26367).all fun x => decide (x≤2) || segment x 105 x

private theorem descend {x h y : ℕ}
    (before : ∀ z<x, ∀ j, outside ((shortcut^[j]) z)=true)
    (ok : segment x h y=true) (d : ℕ) : outside ((shortcut^[d]) y)=true := by
  induction h generalizing y d with
  | zero =>
    rw [segment,decide_eq_true_eq] at ok
    exact before y ok d
  | succ h ih =>
    rw [segment,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with low|⟨this,next⟩
    · exact before y low d
    cases d with
    | zero => exact this
    | succ d =>
      rw [Function.iterate_succ_apply]
      exact ih next d

theorem below (pass : checked=true) {x : ℕ} (lt : x<26367) (d : ℕ) :
    outside ((shortcut^[d]) x)=true := by
  induction x using Nat.strong_induction_on generalizing d with
  | h x ih =>
    have c := List.all_eq_true.mp pass x (List.mem_range.mpr lt)
    rw [Bool.or_eq_true,decide_eq_true_eq] at c
    rcases c with small|run
    · rw [outside,decide_eq_true_eq]
      exact .inl (lt_of_le_of_lt (stopped small d) (by decide))
    exact descend (fun z less t => ih z less (less.trans lt) t) run d

theorem safe (pass : checked=true) : Strict 26367 47516 32768 59049 := by
  intro x le d _ e lo hi edge
  have need : outside ((shortcut^[d]) x)≠true := by
    rw [←profile_end]
    exact fun ok => excluded ok lo hi edge
  have eq : x=26367 := le_antisymm le (le_of_not_gt fun lt => need (below pass lt d))
  subst x
  refine ⟨rfl,?_⟩
  have first : d<16 := by
    by_contra! late
    obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le' late
    rw [Function.iterate_add_apply,show (shortcut^[16]) 26367=23758 by decide +kernel] at need
    exact need (below pass (by decide) h)
  have table : ∀ j∈List.range 16, outside ((shortcut^[j]) 26367)=true ∨ j=15 := by
    decide +kernel
  have at15 := (table d (List.mem_range.mpr first)).resolve_left need
  subst d
  rw [show shortcutProfile 15 26367=(10,47516) by decide +kernel]
  exact (show 32768*3^10≤2^15*1*59049 by decide).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))))

theorem old_test_fails : ¬ Safe 26367 47516 32768 59049 := by
  intro old
  have hit := old 22247 (by decide) 10 (by decide) 1 (by decide +kernel) (by decide +kernel)
  exact (by decide : 22247≠26367) hit.1

end CollatzMarks.Mixed
