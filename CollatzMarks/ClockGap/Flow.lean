import CollatzMarks.ClockGap.Credit

/-! Push a selected subset of the price grid forward one bit.
The mask can be any predicate preserved by shifting one period. -/
namespace CollatzMarks.ClockGap
open Finset Thin LocalFloor
variable {d B : ℕ}

theorem carry (f : ℕ → Prop) [DecidablePred f] (stable : ∀ n, f (period d+n) ↔ f n)
    (wide : period (d+1)<B) (r : ℕ) :
    bucket B (11+d+1) ((grid (d+1)).filter f) r =
      stripLower B (bar (d+1) r) (mix B (bucket B (11+d) ((grid d).filter f)) r) := by
  have step (F : ℕ → ℕ → ℕ) :
      (∑ n∈stage d with f n, F (digit (11+d+1) n) (odds (11+d+1) n)) =
      ∑ n∈grid d with f n, (F (evenR (digit (11+d) n)) (odds (11+d) n) +
        F (oddR (digit (11+d) n)) (odds (11+d) n+1)) := by
    rw [stage,grid,filter_filter,filter_filter,sum_filter,sum_filter,grow,
      sum_range_add,←sum_add_distrib]
    apply sum_congr rfl
    intro n _
    simp only [both,stable]
    by_cases ok : stays d n ∧ f n
    · simp only [if_pos ok,LocalFloor.children]
    simp [ok]
  have route : bucket B (11+d+1) ((stage d).filter f) r=
      mix B (bucket B (11+d) ((grid d).filter f)) r := by
    unfold mix
    rw [distribute,distribute,bucket,sum_filter,
      step (fun i a => if i=r then B^a else 0),sum_add_distrib,mul_sum]
    apply congrArg (_+·)
    refine sum_congr rfl ?_
    intro i _
    simp [pow_succ',mul_ite]
  have small : (stage d).card<B := (card_filter_le ..).trans_lt (by rwa [card_range])
  have low : (((stage d).filter f).filter fun n => digit (11+d+1) n=r).card<B :=
    (card_filter_le ..).trans_lt ((card_filter_le ..).trans_lt small)
  have same (v : ℕ) : stripLower B (bar (d+1) r) v=SievePath.trim B (bar (d+1) r) v := by
    rw [stripLower];split
    · next e => simp [e,SievePath.trim]
    rfl
  rw [same,←route,bucket,bucket,widen,←SievePath.truncate _ _ low]
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [mem_filter]
  by_cases h : digit (11+d+1) n=r <;> simp only [h] <;> aesop

def flow (B : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | d+1 => fun r => credit B (d+1) r +
      stripLower B (bar (d+1) r) (mix B (flow B d) r)

theorem flow_count (wide : period d<B) :
    flow B d=bucket B (11+d) (clearCells d) := by
  induction d with
  | zero =>
    have empty : clearCells 0=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n h
      obtain ⟨g,mem,le,_⟩ := (mem_filter.mp h).2
      exact (valid_tickets g mem).1.not_ge le
    ext r
    simp [flow,empty,bucket]
  | succ d ih =>
    have small : period d<B := by rw [grow] at wide;omega
    have stable (n : ℕ) : paid d (period d+n) ↔ paid d n := by
      rw [←paid_period d (period d+n),Nat.add_mod_left,paid_period]
    ext r
    rw [flow,ih small,←Nat.add_assoc]
    change credit B (d+1) r + stripLower B (bar (d+1) r)
      (mix B (bucket B (11+d) ((grid d).filter (paid d))) r)=_
    rw [←carry _ stable wide,←opening]
    change bucket B (11+d+1) (arriving d) r+bucket B (11+d+1) (inherited d) r=_
    simp only [bucket,sum_filter,arriving]
    exact sum_sdiff (f:=fun n => if digit (11+d+1) n=r then B^odds (11+d+1) n else 0)
      (old_subset d)

end CollatzMarks.ClockGap
