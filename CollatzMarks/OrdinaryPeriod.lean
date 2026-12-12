import CollatzMarks.GateCount

/-! Every return to an odd value has fully paid each odd step's first
halving. The original and shortcut return lengths therefore add exactly. -/

namespace CollatzMarks.Cycle

open Thin

theorem ordinary_to_short {x y j : ℕ} (hy : y%2=1) (hit : (collatzStep^[j]) x=y) :
    ∃ t, (shortcut^[t]) x=y ∧ t+odds t x=j := by
  induction j using Nat.strong_induction_on generalizing x with
  | h j ih =>
    cases j with
    | zero => exact ⟨0,hit,rfl⟩
    | succ j =>
      by_cases e : x%2=0
      · have step : collatzStep x=shortcut x := by simp [collatzStep,Nat.even_iff,shortcut,e]
        rw [Function.iterate_succ_apply,step] at hit
        obtain ⟨b,hb,price⟩ := ih j (by omega) hit
        refine ⟨b+1,by rwa [Function.iterate_succ_apply],?_⟩
        change b+1+(odds b (shortcut x)+oddUpdate x)=j+1
        rw [show oddUpdate x=0 by simp [oddUpdate,e]]
        omega
      · cases j with
        | zero =>
          have first : collatzStep x=3*x+1 := by simp [collatzStep,Nat.even_iff,e]
          rw [Function.iterate_one,first] at hit
          omega
        | succ j =>
          have hh : (collatzStep^[2]) x=shortcut x := by
            simpa [oddUpdate,e] using ordinary_shortcut x
          rw [show j+1+1=j+2 by omega,Function.iterate_add_apply collatzStep j 2,hh] at hit
          obtain ⟨b,hb,price⟩ := ih j (by omega) hit
          refine ⟨b+1,by rwa [Function.iterate_succ_apply],?_⟩
          change b+1+(odds b (shortcut x)+oddUpdate x)=j+1+1
          rw [show oddUpdate x=1 by simp [oddUpdate,e]]
          omega

/-- Move the original cycle's starting point to an odd term.
The ordinary period is unchanged by this move. -/
theorem rebase {n p : ℕ} (hn : 4<n) (hp : 0<p) (cycle : (collatzStep^[p]) n=n) :
    ∃ x t : ℕ, 2<x ∧ 0<t ∧ (shortcut^[t]) x=x ∧ p=t+odds t x := by
  obtain ⟨k,x,hodd,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n≠0) 2 (by decide)
  have odd : x%2=1 := by rw [Nat.dvd_iff_mod_eq_zero] at hodd;omega
  have first : (collatzStep^[k]) n=x := by rw [he,halve_pow]
  have over : 2<x := by
    by_contra! small
    have one : x=1 := by omega
    have turns (i : ℕ) : (collatzStep^[p*i]) n=n := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Nat.mul_succ,Function.iterate_add_apply,cycle,ih]
    have late := turns k
    have hk := Nat.le_mul_of_pos_left k hp
    rw [show p*k=p*k-k+k by omega,Function.iterate_add_apply,first,one] at late
    exact Reverse.loop_avoids hn _ late
  have ret : (collatzStep^[p]) x=x := by
    rw [←first,←Function.iterate_add_apply,Nat.add_comm p k,Function.iterate_add_apply,cycle]
  obtain ⟨t,hit,price⟩ := ordinary_to_short odd ret
  have pos : 0<t := by
    by_contra! h
    rw [show t=0 by omega] at price
    change 0=p at price
    omega
  exact ⟨x,t,over,pos,hit,price.symm⟩

theorem ordinary_period {n p : ℕ} (hn : 4<n) (hp : 0<p)
    (cycle : (collatzStep^[p]) n=n) : 24857 ≤ p := by
  obtain ⟨x,t,hx,ht,hc,he⟩ := rebase hn hp cycle
  obtain ⟨period,odd⟩ := minimum_period hx ht hc
  omega

theorem ordinary_if_71 (floor : Floor (2^71)) {n p : ℕ} (hn : 4<n) (hp : 0<p)
    (cycle : (collatzStep^[p]) n=n) :
    p=186265759595 ∨ 355504839929 ≤ p := by
  obtain ⟨x,t,hx,ht,hc,he⟩ := rebase hn hp cycle
  by_cases small : t<217976794617
  · left
    obtain ⟨a,b⟩ := exceptional_pair floor hx ht hc small
    rw [he,b,a]
  right
  have low := lower ht hc
  have bound : 137528045312 ≤ odds t x := by
    by_contra! few
    have given := upper (A:=3*2^71+1) (B:=2^71) (M:=1) (by decide) (by decide)
      (by unfold Blocks.Pass;decide +kernel) (by omega)
      (above floor (by omega) (never_one hx ht hc)) hc
    have pos : 0<odds t x := lt_of_lt_of_le (by decide) (period_if_71 floor hx ht hc).2
    have rat := ratio_upper (d:=6586818670) (c:=10439860591)
      (by decide) pos given (by decide +kernel)
    clear given low floor
    omega
  omega

end CollatzMarks.Cycle
