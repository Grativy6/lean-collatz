import CollatzMarks.LocalFloor.Layers

/-! Store the count for score c in digit c of a base-B number,
using one such number for each state modulo 27. -/
namespace CollatzMarks.LocalFloor
open Finset Thin
variable {d t r B : ℕ}

def incoming (f : ℕ → ℕ) (r : ℕ) :=
  (List.range 27).filter (fun i => decide (f i = r))

def mix (B : ℕ) (p : ℕ → ℕ) (r : ℕ) :=
  ((incoming evenR r).map p).sum + B*((incoming oddR r).map p).sum

def bucket (B t : ℕ) (s : Finset ℕ) (r : ℕ) :=
  ∑ n∈s with digit t n=r, B^odds t n

theorem distribute (f : ℕ → ℕ) (B t r : ℕ) (s : Finset ℕ) :
    ((incoming f r).map (bucket B t s)).sum =
      ∑ n∈s, if f (digit t n)=r then B^odds t n else 0 := by
  rw [incoming,←List.sum_toFinset _ (List.nodup_range.filter _),List.toFinset_filter,
    List.toFinset_range]
  simp only [decide_eq_true_eq,bucket,sum_filter]
  rw [←sum_filter,sum_comm]
  apply sum_congr rfl
  intro n _
  have low : digit t n < 27 := Nat.mod_lt _ (by decide)
  rw [sum_ite_eq]
  simp [low]

theorem advance (B d r : ℕ) :
    bucket B (11+d+1) (stage d) r=mix B (bucket B (11+d) (grid d)) r := by
  unfold mix
  rw [distribute,distribute,bucket,sum_filter,
    fork (fun i a => if i=r then B^a else 0),sum_add_distrib,mul_sum]
  apply congrArg (_+·)
  refine sum_congr rfl ?_
  intro i _
  simp [pow_succ',mul_ite]

theorem all_scores (B t : ℕ) (s : Finset ℕ) :
    ((List.range 27).map (bucket B t s)).sum = ∑ n∈s, B^odds t n := by
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  unfold bucket
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  have low : digit t n < 27 := Nat.mod_lt _ (by decide)
  simp [low]

theorem prune (wide : period (d+1)<B) (r : ℕ) :
    bucket B (11+d+1) (grid (d+1)) r =
      SievePath.trim B (bar (d+1) r) (mix B (bucket B (11+d) (grid d)) r) := by
  have small : ((stage d).filter fun n => digit (11+d+1) n=r).card<B :=
    (card_filter_le ..).trans_lt ((card_filter_le ..).trans_lt (by rwa [card_range]))
  rw [←advance,bucket,bucket,widen,←SievePath.truncate _ _ small]
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [mem_filter]
  by_cases h : digit (11+d+1) n=r <;> simp [h]

end CollatzMarks.LocalFloor
