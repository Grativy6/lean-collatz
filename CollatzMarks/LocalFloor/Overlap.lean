import CollatzMarks.LocalFloor.Fresh

/-! Count only the intersection of the clock progressions
with the still surviving cells. Both children of a previously
marked parent retain the mark. Each faces the next price test. -/
namespace CollatzMarks.LocalFloor
open Finset Thin
open scoped Classical
variable {d B : ℕ}

noncomputable def lifted (d : ℕ) := (stage d).filter (tag d)

theorem marked_fork (F : ℕ → ℕ → ℕ) (d : ℕ) :
    (∑ n∈lifted d, F (digit (11+d+1) n) (odds (11+d+1) n)) =
    ∑ n∈marked d, (F (evenR (digit (11+d) n)) (odds (11+d) n) +
      F (oddR (digit (11+d) n)) (odds (11+d) n+1)) := by
  rw [lifted,marked,stage,grid,filter_filter,filter_filter,sum_filter,sum_filter,grow,
    sum_range_add,←sum_add_distrib]
  apply sum_congr rfl
  intro n _
  simp only [both,tag_shift]
  by_cases ok : stays d n ∧ tag d n
  · simp only [if_pos ok,children]
  simp [ok]

theorem marked_advance (B d r : ℕ) :
    bucket B (11+d+1) (lifted d) r=mix B (bucket B (11+d) (marked d)) r := by
  unfold mix
  rw [distribute,distribute,bucket,sum_filter,
    marked_fork (fun i a => if i=r then B^a else 0),sum_add_distrib,mul_sum]
  apply congrArg (_+·)
  refine sum_congr rfl ?_
  intro i _
  simp [pow_succ',mul_ite]

theorem marked_prune (wide : period (d+1)<B) (r : ℕ) :
    bucket B (11+d+1) (prior d) r =
      SievePath.trim B (bar (d+1) r) (mix B (bucket B (11+d) (marked d)) r) := by
  have few : (stage d).card<B := (card_filter_le ..).trans_lt (by rwa [card_range])
  have small : ((lifted d).filter fun n => digit (11+d+1) n=r).card<B :=
    (card_filter_le ..).trans_lt ((card_filter_le ..).trans_lt few)
  rw [←marked_advance,bucket,bucket,prior,widen,←SievePath.truncate _ _ small]
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [lifted,mem_filter]
  by_cases h : digit (11+d+1) n=r <;> simp only [h] <;> aesop

theorem partition (B d r : ℕ) :
    bucket B (11+d+1) (marked (d+1)) r =
      deposit B (d+1) r + bucket B (11+d+1) (prior d) r := by
  rw [←at_entry]
  simp only [bucket,sum_filter,fresh]
  exact (sum_sdiff (prior_subset _)).symm

def extraRun (B : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | d+1 => fun r => deposit B (d+1) r +
      stripLower B (bar (d+1) r) (mix B (extraRun B d) r)

theorem marked_count (wide : period d<B) :
    extraRun B d=bucket B (11+d) (marked d) := by
  induction d with
  | zero =>
    have empty : marked 0=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n h
      obtain ⟨k,t,hi,le,_⟩ := (mem_filter.mp h).2
      omega
    ext r
    simp [extraRun,empty,bucket]
  | succ d ih =>
    have small : period d<B := by rw [grow] at wide;omega
    ext r
    rw [extraRun,ih small,←Nat.add_assoc,partition,marked_prune wide]
    simp only [stripLower]
    split
    · next e => simp [e,SievePath.trim]
    rfl

end CollatzMarks.LocalFloor
