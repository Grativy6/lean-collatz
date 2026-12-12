import CollatzMarks.Mixed.Alignment

/-! Decide which live switch to remove by comparing the two clocks.
Only the relative sizes of the switch sites are needed. -/
namespace CollatzMarks.Phase
open Stitch IntervalMap ExitBudget AfterTurn
open private growth envelope short_meeting count_le from CollatzMarks.Window

variable {x y i j r : ℕ}

private theorem both (h : 2^i∣x+1) : 2^i∣3*x+2+1 := by
  rw [show 3*x+2+1=3*(x+1) by omega]
  exact dvd_mul_of_dvd_right h _

/-- The last unmatched pair occurs just after the first even value.
Both readings have only the even predecessor at that moment. -/
theorem split_time (live : Live x) :
    ∃ r, 2^r∣x+1 ∧ ((shortcut^[r+1]) x)%3=1 ∧
      ((shortcut^[r+1]) (3*x+2))%3=1 ∧ ((shortcut^[r+1]) (3*x+2))%2=0 ∧
      ∀ t ≥ r+2, (shortcut^[t]) x=(shortcut^[t]) (3*x+2) := by
  obtain ⟨o,r,u,h,odd,exit⟩ := live
  have d : 2^r∣x+1 := ⟨u,h⟩
  have e := end_eq h
  have f := end_eq (n:=3*x+2) (r:=r) (u:=3*u) (by rw [Nat.mul_left_comm,←h];omega)
  rw [Nat.mul_left_comm,←e] at f
  have tri : endValue x r%3=2 := by
    cases r with
    | zero => simp at h;omega
    | succ r => rw [pow_succ',Nat.mul_assoc] at e;omega
  have last : (shortcut^[r+1]) x%2=1 ∧ (shortcut^[r+1]) x%3=1 ∧
      (shortcut^[r+1]) (3*x+2)=3*((shortcut^[r+1]) x)+1 := by
    simp only [Function.iterate_succ_apply',end_rise d,end_rise (both d)]
    rw [shortcut,if_pos (by omega),shortcut,if_pos (by omega)]
    omega
  refine ⟨r,d,last.2.1,by omega,by omega,?_⟩
  intro t le
  obtain ⟨n,rfl⟩ : ∃ n, t=n+(r+2) := ⟨t-(r+2),by omega⟩
  conv_lhs => rw [Function.iterate_add_apply]
  conv_rhs => rw [Function.iterate_add_apply]
  apply congrArg (shortcut^[n])
  conv_lhs => rw [Function.iterate_succ_apply',shortcut,if_neg (by omega)]
  conv_rhs => rw [Function.iterate_succ_apply',shortcut,if_pos (by omega),last.2.2]

private theorem unique_in (eq : shortcut x=shortcut y) (tri : shortcut x%3=1) : x=y := by
  unfold shortcut at eq tri
  split_ifs at * <;> omega

theorem drop_left (lx : Live x) (ly : Live y) (size : y<3*x+2) (le : j ≤ i)
    (hit : (shortcut^[i]) (3*x+2)=(shortcut^[j]) y) :
    (shortcut^[i]) x=(shortcut^[j]) y := by
  obtain ⟨r,run,_,digit,even,done⟩ := split_time lx
  by_cases big : r+2 ≤ i
  · exact (done i big).trans hit
  exfalso
  by_cases early : i ≤ r
  · exact size.not_ge (short_meeting ((pow_dvd_pow 2 early).trans (both run)) le hit)
  rw [show i=r+1 by omega] at hit
  cases j with
  | zero => have := ly.1; rw [hit,Function.iterate_zero_apply] at even; omega
  | succ j =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at hit
    rw [Function.iterate_succ_apply'] at digit
    exact size.not_ge (short_meeting (both run) (by omega) (unique_in hit digit))

private theorem separate (full : (shortcutProfile i x).1=i) :
    (shortcut^[i]) x≠(shortcut^[i]) (3*x+2) := by
  induction i generalizing x with
  | zero => simp; omega
  | succ i ih =>
    change (shortcutProfile i (shortcut x)).1+oddUpdate x=i+1 at full
    have := count_le i (shortcut x)
    have parity : x%2≠0 := by
      intro even
      simp [oddUpdate,even] at full
      omega
    have step : shortcut (3*x+2)=3*shortcut x+2 := by
      rw [shortcut,if_neg (by omega),shortcut,if_neg parity];omega
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,step]
    rw [oddUpdate,if_neg parity] at full
    exact ih (by omega)

/-- A trajectory which has already synchronized with its own switch
has used at least one halving. To catch a rising y in no more ticks,
its original height has to pay a factor of three. -/
private theorem paid (le : i ≤ j) (rise : 2^j∣y+1)
    (hit : (shortcut^[i]) x=(shortcut^[j]) y)
    (sync : (shortcut^[i]) x=(shortcut^[i]) (3*x+2)) : 3*y≤x := by
  have gap : (shortcutProfile i x).1+1 ≤ i :=
    lt_of_le_of_ne (count_le i x) (fun eq => separate eq sync)
  have lo : 3^i*(y+1) ≤ 2^i*((shortcut^[i]) x+1) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    calc
      _ ≤ 3^d*(3^i*(y+1)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) d)
      _ = 2^d*(2^i*((shortcut^[i]) x+1)) := by
        rw [hit,←Nat.mul_assoc,←Nat.mul_assoc,←pow_add,←pow_add,Nat.add_comm d,growth rise]
  have hi := lo.trans (envelope i x).2
  rw [Nat.mul_add,Nat.mul_one] at hi
  have bound := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<3) gap)
  rw [pow_succ,Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_left (bound.trans (by omega)) (by positivity)

theorem drop_right (lx : Live x) (ly : Live y) (size : x<3*y) (le : i ≤ j)
    (hit : (shortcut^[i]) (3*x+2)=(shortcut^[j]) y) :
    (shortcut^[i]) (3*x+2)=(shortcut^[j]) (3*y+2) := by
  rcases same_clocks lx ly (c:=(i,j)) hit with h|h
  · change (shortcut^[i]) x=(shortcut^[j]) y at h
    have sync := h.trans hit.symm
    obtain ⟨r,run,digit,_,_,done⟩ := split_time ly
    by_cases big : r+2 ≤ j
    · exact hit.trans (done j big)
    exfalso
    by_cases early : j ≤ r
    · exact size.not_ge (paid le ((pow_dvd_pow 2 early).trans run) h sync)
    rw [show j=r+1 by omega] at h hit
    cases i with
    | zero => simp at sync;omega
    | succ i =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at hit h
      rw [Function.iterate_succ_apply'] at digit
      have a := (unique_in h.symm digit).symm
      exact size.not_ge (paid (by omega) run a (a.trans (unique_in hit.symm digit)))
  · exact h

end CollatzMarks.Phase
