import CollatzMarks.LocalFloor.Buckets

/-! The price now depends on recent history. A run of odd steps
still gives a surviving refinement at every finite depth. -/
namespace CollatzMarks.LocalFloor
open Thin SievePath
open private profile_shift profile_end from CollatzMarks.Window
open private odds_next from CollatzMarks.Thin
variable {n a d k : ℕ}

theorem first_digit (ok : Refined.Candidate n) : digit 11 n=digit 11 (n%2048) := by
  have high := score0 ok
  rw [initial] at high
  have h : 27 ∣ 3^(shortcutProfile 11 (n%2048)).1 :=
    pow_dvd_pow 3 (show 3≤odds 11 (n%2048) by omega)
  unfold digit
  rw [←profile_end,←profile_end 11 (n%2048)]
  conv_lhs => rw [show n=2^11*(n/2048)+n%2048 by omega,profile_shift]
  exact Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left h _)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem short : ∀ i∈rows, weight i=0 ∨ ∀ j∈List.range 6,
    bar j ((oddR^[j]) (digit 11 i))≤odds 11 i+j := by decide +kernel

theorem rising_price (ok : Refined.Candidate n) (d : ℕ) :
    bar d ((oddR^[d]) (digit 11 n)) ≤ odds 11 n+d := by
  by_cases early : d<6
  · rw [initial,first_digit ok]
    have inside : n%2048∈rows :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),decide_eq_true ok.1⟩
    rcases short _ inside with none|yes
    · rw [lookup,Route.columnCount,List.countP_eq_zero] at none
      have h := none (n%2187) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
      have keep := ok.2
      simp [keep] at h
    exact yes _ (List.mem_range.mpr early)
  have hi : ∀ i, extra i ≤ 1097 := by intro i;unfold extra;split <;> decide
  have := hi ((oddR^[d]) (digit 11 n))
  have := score0 ok
  unfold bar
  omega

theorem opening (keep : key n∈live) : passes 0 n := by
  intro j le
  rw [show j=0 by omega]
  exact rising_price ((read _).mp keep).1 0

theorem rise_state (full : odds (11+d) n=odds 11 n+d) :
    digit (11+d) n=(oddR^[d]) (digit 11 n) ∧
    ∀ j≤d, digit (11+j) n=(oddR^[j]) (digit 11 n) ∧ odds (11+j) n=odds 11 n+j := by
  induction d with
  | zero =>
    exact ⟨rfl,fun j hj => by rw [show j=0 by omega];exact ⟨rfl,rfl⟩⟩
  | succ d ih =>
    have le (j : ℕ) : odds (11+j) n≤odds 11 n+j := by
      induction j with
      | zero => exact le_rfl
      | succ j prior =>
        rw [←Nat.add_assoc,odds_next,oddUpdate]
        split <;> omega
    have curr := le d
    have more := full
    rw [←Nat.add_assoc,odds_next,oddUpdate] at more
    have odd : (shortcut^[11+d]) n%2≠0 := by intro h;rw [if_pos h] at more;omega
    rw [if_neg odd] at more
    obtain ⟨prev,all⟩ := ih (by omega)
    have eq : digit (11+(d+1)) n=(oddR^[d+1]) (digit 11 n) := by
      rw [←Nat.add_assoc,Function.iterate_succ_apply',←prev]
      exact gate_odd (fun r _ => r) _ _ odd
    refine ⟨eq,?_⟩
    intro j hj
    rcases hj.eq_or_lt with rfl|lt
    · exact ⟨eq,full⟩
    exact all _ (by omega)

theorem every_level (keep : key a∈live) (d : ℕ) :
    ∃ k<2^d, passes d (start a k) := by
  obtain ⟨k,small,high⟩ := rising_child a d
  have yes : key (start a k)∈live := by rwa [fixed]
  have base : odds 11 (start a k)=odds 11 a := by
    rw [initial,initial a,show start a k%2048=a%2048 from congrArg Prod.fst (fixed _ _)]
  have state := rise_state (n:=start a k) (d:=d) (by rw [base];exact high)
  refine ⟨k,small,?_⟩
  intro j le
  rw [(state.2 j le).1,(state.2 j le).2]
  exact rising_price ((read _).mp yes).1 _

end CollatzMarks.LocalFloor
