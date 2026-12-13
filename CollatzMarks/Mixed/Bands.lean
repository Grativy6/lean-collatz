import CollatzMarks.Mixed.Sharp

/-! An integer path may hit the top of a higher band without ever
supplying the alleged shortcut. The old test rejects this example. -/
namespace CollatzMarks.Mixed
open AfterTurn
open private profile_end from CollatzMarks.Window
open private stopped from CollatzMarks.AfterTurn.Finite

namespace BandCheck

/-- The last integer of the first positive band is harmless.
Six bands suffice for the two finite base checks. -/
def outside (b y : ℕ) : Bool :=
  decide (y<b ∨ y=3*b+2 ∨
    b+1≤y ∧ y<3*b ∨
    3*(b+1)≤y ∧ y<3^2*b ∨
    3^2*(b+1)≤y ∧ y<3^3*b ∨
    3^3*(b+1)≤y ∧ y<3^4*b ∨
    3^4*(b+1)≤y ∧ y<3^5*b ∨
    3^5*(b+1)≤y ∧ y<3^6*b)

variable {a b D : ℕ}

theorem excluded {e y : ℕ} (large : 2<b) (yes : outside b y=true)
    (lo : 3^e*b≤y) (hi : y+1≤3^e*(b+1)) (top : y+1=3^e*(b+1) → e=0) : False := by
  rw [outside,decide_eq_true_eq] at yes
  norm_num at yes
  have le : e<6 := by
    by_contra! huge
    have limit := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<3) huge)
    norm_num at limit
    omega
  interval_cases e <;> norm_num at lo hi top <;> omega

/-- Stop as soon as a checked smaller start takes over. -/
def segment (b x : ℕ) : ℕ → ℕ → Bool
  | 0,y => decide (y<x)
  | h+1,y => decide (y<x) || (outside b y && segment b x h (shortcut y))

def checked (a b D : ℕ) := (List.range a).all fun x => decide (x≤2) || segment b x D x

private theorem descend {x h y : ℕ}
    (before : ∀ z<x, ∀ j, outside b ((shortcut^[j]) z)=true)
    (ok : segment b x h y=true) (d : ℕ) : outside b ((shortcut^[d]) y)=true := by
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

theorem below (large : 2<b) (pass : checked a b D=true) {x : ℕ} (lt : x<a) (d : ℕ) :
    outside b ((shortcut^[d]) x)=true := by
  induction x using Nat.strong_induction_on generalizing d with
  | h x ih =>
    have c := List.all_eq_true.mp pass x (List.mem_range.mpr lt)
    rw [Bool.or_eq_true,decide_eq_true_eq] at c
    rcases c with small|run
    · rw [outside,decide_eq_true_eq]
      exact .inl (lt_of_le_of_lt (stopped small d) large)
    exact descend (fun z less t => ih z less (less.trans lt) t) run d

theorem sound {A B t : ℕ} (large : 2<b) (pass : checked a b D=true)
    (drop : (shortcut^[t]) a<a)
    (table : ∀ j∈List.range t, outside b ((shortcut^[j]) a)=true ∨
      A*3^(shortcutProfile j a).1≤2^j*B) : Strict a b A B := by
  intro x le d _ e lo hi edge
  have need : outside b ((shortcut^[d]) x)≠true := by
    rw [←profile_end]
    exact fun yes => excluded large yes lo hi edge
  have eq : x=a := le_antisymm le (le_of_not_gt fun lt => need (below large pass lt d))
  subst x
  refine ⟨rfl,?_⟩
  have first : d<t := by
    by_contra! late
    obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le' late
    rw [Function.iterate_add_apply] at need
    exact need (below large pass drop h)
  have bound := (table d (List.mem_range.mpr first)).resolve_left need
  exact bound.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity)))

end BandCheck

abbrev outside := BandCheck.outside 47516
abbrev segment := BandCheck.segment 47516
def checked := BandCheck.checked 26367 47516 105

theorem excluded {e y : ℕ} (yes : outside y=true)
    (lo : 3^e*47516≤y) (hi : y+1≤3^e*47517) (top : y+1=3^e*47517 → e=0) : False :=
  BandCheck.excluded (by decide : 2<47516) yes lo hi top

theorem below (pass : checked=true) {x : ℕ} (lt : x<26367) (d : ℕ) :
    outside ((shortcut^[d]) x)=true :=
  BandCheck.below (by decide : 2<47516) (D:=105) pass lt d

theorem safe (pass : checked=true) : Strict 26367 47516 32768 59049 := by
  exact BandCheck.sound (D:=105) (t:=16) (by decide) pass (by decide +kernel) (by decide +kernel)

theorem old_test_fails : ¬ Safe 26367 47516 32768 59049 := by
  intro old
  have hit := old 22247 (by decide) 10 (by decide) 1 (by decide +kernel) (by decide +kernel)
  exact (by decide : 22247≠26367) hit.1

end CollatzMarks.Mixed
