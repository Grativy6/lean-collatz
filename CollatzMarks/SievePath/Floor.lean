import CollatzMarks.Thin

/-! A checkpoint is prime to three and so are all subsequent
states. Every such state on a still unresolved path is above
the verified interval. Use both facts at every prefix. -/
namespace CollatzMarks.SievePath
open Thin
open private reachable safe_height odds_next from CollatzMarks.Thin
variable {n x : ℕ}

theorem prime (init : n%3≠0) (i : ℕ) : (shortcut^[i]) n%3≠0 := by
  induction i with
  | zero => exact init
  | succ i ih =>
    rw [Function.iterate_succ_apply',shortcut]
    split <;> omega

theorem height (init : n%3≠0) (bad : ¬Resolved n) (i : ℕ) :
    3*(n+1)≤32*((shortcut^[i]) n+1) ∧ 1048576≤(shortcut^[i]) n+1 := by
  let x := (shortcut^[i]) n
  have pos : 0<n := by omega
  have unit : x%3≠0 := prime init i
  obtain ⟨j,go⟩ := reachable n i
  have meet : Meet n x := ⟨j,0,go⟩
  have bound : 4478976<x := by
    by_contra! low
    exact bad (.inl (meet.reachesOne_iff.mpr (reaches_one_through_period x (by omega) low)))
  change 3*(n+1)≤32*(x+1) ∧ 1048576≤x+1
  refine ⟨?_,by omega⟩
  by_cases even : x%2=0
  · have h := (safe_height pos bad (i+1)).1
    rw [Function.iterate_succ_apply',shortcut,if_pos even] at h
    change n+1≤16*(x/2+1) at h
    omega
  by_cases tag : x%3=1
  · by_contra! low
    exact bad (.inr ⟨4*x+1,by omega,by omega,meet.trans (meets_four_mul_add_one (by omega))⟩)
  obtain ⟨p,t,rem,hit,price⟩ := bounded_ancestor_of_two_mod_three
    (show x%2=1 by omega) (by omega)
  by_contra! low
  exact bad (.inr ⟨p,by omega,rem,meet.trans ⟨0,t,hit.symm⟩⟩)

private theorem single (hx : 1048576≤x+1) :
    2097152*(shortcut x+1)≤1048577*3^(oddUpdate x)*(x+1) := by
  by_cases e : x%2=0 <;> simp [shortcut,oddUpdate,e] <;> omega

theorem growth (init : n%3≠0) (bad : ¬Resolved n) (t : ℕ) :
    2097152^t*((shortcut^[t]) n+1)≤1048577^t*3^(odds t n)*(n+1) := by
  induction t with
  | zero => simp [odds,shortcutProfile]
  | succ t ih =>
    let x := (shortcut^[t]) n
    have h := single (height init bad t).2
    rw [Function.iterate_succ_apply',odds_next,pow_succ,pow_succ,pow_add]
    calc
      _ = 2097152^t*(2097152*(shortcut x+1)) := by ring
      _ ≤ 2097152^t*(1048577*3^(oddUpdate x)*(x+1)) := Nat.mul_le_mul_left _ h
      _ = 1048577*3^(oddUpdate x)*(2097152^t*(x+1)) := by ring
      _ ≤ 1048577*3^(oddUpdate x)*(1048577^t*3^(odds t n)*(n+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by unfold x;ring

theorem needed (init : n%3≠0) (bad : ¬Resolved n) (t : ℕ) :
    3*2097152^t≤32*1048577^t*3^(odds t n) := by
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<n+1)
  have low := (height init bad t).1
  have high := growth init bad t
  calc
    _ = 2097152^t*(3*(n+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ low
    _ = 32*(2097152^t*((shortcut^[t]) n+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ high
    _ = _ := by ring

end CollatzMarks.SievePath
