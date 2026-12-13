import CollatzMarks.Mixed.Beyond

/-! The two rises have lengths r and r+1. Truncate each separately.
If one side ends before the comparison threshold, keep it in full. -/
namespace CollatzMarks.Entrance
open Mirror Reverse ExitBudget IntervalMap
variable {k r p n m d c : ℕ}

theorem cutoff_four {d : ℕ} (cap : d≤13) : ¬Possible false 4 d := by
  have no := (noMirror_complete (r:=4) (h:=9) (n:=50) (by decide +kernel)).mp
    (by decide +kernel)
  rw [first_clock (r:=4) (h:=10) (a:=53) (by decide) (by decide +kernel)
    (by decide +kernel) (fun a t hit ct => no a t hit ct)]
  interval_cases d <;> decide

theorem clip (small : p<n) (run : 2^r∣n+1)
    (active : 0<m) (stop : ¬Possible false (m+1) d) :
    Seen p n d (2*r) ↔ Seen p n d (2*min r m) := by
  rcases le_total r m with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,compress small run active h stop,
    compress small ((pow_dvd_pow 2 h).trans run) active le_rfl stop]

private theorem end_test (pos : 0<c) (size : 6^d≤k) (scale : n+1=c*(k+1))
    (run : 2^r∣n+1) (rise : 0<r) (active : 0<m) (stop : ¬Possible false (m+1) d) :
    (∃ p>0, p<k ∧ Seen p n d (2*r)) ↔ test (min r m) d c k=true := by
  have le := Nat.le_mul_of_pos_left (k+1) pos
  have prefixRun := (pow_dvd_pow 2 (min_le_left r m)).trans run
  have aux (p : ℕ) (low : p<k) : Seen p n d (2*r) ↔
      AtCost p (endValue n (min r m)) (min r m+d) := by
    rw [clip (by omega : p<n) run active stop,at_last,rise_count prefixRun];rfl
  rw [←arrive pos size (by omega : 0<min r m) scale prefixRun]
  exact ⟨fun ⟨p,hp,lt,h⟩ => ⟨p,hp,lt,(aux p lt).mp h⟩,
    fun ⟨p,hp,lt,h⟩ => ⟨p,hp,lt,(aux p lt).mpr h⟩⟩

def clipped (m d k r : ℕ) :=
  test (min r m) d 1 k || test (min (r+1) m) d 2 k

theorem all_rises (turn : Turn k r) (long : 2≤r) (size : 6^d≤k)
    (active : 0<m) (stop : ¬Possible false (m+1) d) :
    Has k r d ↔ clipped m d k r=true := by
  have run : 2^r∣k+1 := ⟨_,turn.choose_spec.1⟩
  have alt : 2^(r+1)∣2*k+1+1 := by
    rw [pow_succ',show 2*k+1+1=2*(k+1) by omega]
    exact Nat.mul_dvd_mul_left 2 run
  rw [clipped,Bool.or_eq_true,
    ←end_test (by decide : 0<1) size (by omega) run (by omega) active stop,
    ←end_test (by decide : 0<2) size (by omega) alt (by omega) active stop]
  have eq (p : ℕ) (le : p<k) :=
    (final_half (d:=d) le turn long).trans (both le turn long)
  constructor
  · rintro ⟨p,hp,lt,h⟩
    rcases (eq p lt).mp h with a|b
    · exact .inl ⟨p,hp,lt,a⟩
    exact .inr ⟨p,hp,lt,b⟩
  rintro (⟨p,hp,lt,h⟩|⟨p,hp,lt,h⟩)
  · exact ⟨p,hp,lt,(eq p lt).mpr (.inl h)⟩
  exact ⟨p,hp,lt,(eq p lt).mpr (.inr h)⟩

theorem all_budgets (turn : Turn k r) (long : 2≤r) (size : 6^d≤k) :
    Has k r d ↔ clipped (2*d+1) d k r=true :=
  all_rises turn long size (by omega) (horizon d)

end CollatzMarks.Entrance
