import CollatzMarks.Spare.Slope

/-! Below the analytic floor check a short forward path for each
possible smaller start. A successful end of the scan must already
be over budget. It cannot stand for an unexamined suffix. -/
namespace CollatzMarks.Spare
open Thin Entrance IntervalMap PairArrival Halving
variable {p x t a f c n k r s d : ℕ}

def scanPrefix (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, a, _ => decide (11<a)
  | f+1, x, a, t =>
    decide (11<a) ||
      (decide (2*(x+1)<3*(p+2) ∨ 3*2^t<2*3^a) &&
       decide (2*(x+1)<6*(p+2) ∨ 6*2^t<2*3^a) &&
       scanPrefix p f (shortcut x) (a+oddUpdate x) (t+1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked_low :
    (List.range 563).all (fun i => scanPrefix (i+1) 32 (i+1) 0 0)=true := by
  decide +kernel

private theorem sound (ok : scanPrefix p f x a t=true)
    (shape : c=3 ∨ c=6) (cap : a+odds s x≤11)
    (high : c*(p+2)≤2*((shortcut^[s]) x+1)) :
    c*2^(t+s)<2*3^(a+odds s x) := by
  induction s generalizing f t x a with
  | zero =>
    change a+0≤11 at cap
    rw [Function.iterate_zero_apply] at high
    cases f with
    | zero => simp [scanPrefix] at ok;omega
    | succ f =>
      simp only [scanPrefix,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
      change c*2^t<2*3^a
      rcases shape with rfl|rfl <;> omega
  | succ s ih =>
    change a+(odds s (shortcut x)+oddUpdate x)≤11 at cap
    cases f with
    | zero => simp [scanPrefix] at ok;omega
    | succ f =>
      rw [scanPrefix,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
      rw [Function.iterate_succ_apply] at high
      have step := ih ((ok.resolve_left (by omega)).2) (by omega) high
      change c*2^(t+(s+1))<2*3^(a+(odds s (shortcut x)+oddUpdate x))
      rw [show t+(s+1)=t+1+s by omega,show a+(odds s (shortcut x)+oddUpdate x)=
        a+oddUpdate x+odds s (shortcut x) by omega]
      exact step

theorem low_price (pos : 0<p) (small : p<564) (shape : c=3 ∨ c=6)
    (cap : odds s p≤11) (high : c*(p+2)≤2*((shortcut^[s]) p+1)) :
    c*2^s<2*3^(odds s p) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have ok := List.all_eq_true.mp checked_low i (List.mem_range.mpr (by omega))
  simpa only [zero_add] using sound ok shape (by simpa only [zero_add] using cap) high

end CollatzMarks.Spare
