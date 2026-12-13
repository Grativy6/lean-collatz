import CollatzMarks.LocalFloor.Start

/-! Every transition comes from an actual parity split.
Computations skip the exponentiation in unoccupied states. -/
namespace CollatzMarks.LocalFloor
open Finset Thin
variable {d B : ℕ}

def stripLower (B h x : ℕ) := if x=0 then 0 else SievePath.trim B h x

def run (B : ℕ) : ℕ → ℕ → ℕ
  | 0 => boot B
  | d+1 => fun r => stripLower B (bar (d+1) r) (mix B (run B d) r)

def total (d : ℕ) := ((List.range 27).map (run (2^(d+23)+1) d)).sum % 2^(d+23)

theorem track (wide : period d<B) :
    run B d=bucket B (11+d) (grid d) := by
  induction d with
  | zero =>
    exact funext (fun r => (begin_bucket B r).symm)
  | succ d ih =>
    have short : period d<B := by rw [grow] at wide;omega
    ext r
    rw [run,ih short,←Nat.add_assoc,prune wide]
    simp only [stripLower]
    split
    · next eq => simp [SievePath.trim,eq]
    rfl

theorem counted (d : ℕ) : total d=(grid d).card := by
  have w := bound d
  have small : (grid d).card<2^(d+23) :=
    (card_filter_le ..).trans_lt ((card_range _).trans_lt w)
  have h := SievePath.unpacked (grid d) (odds (11+d)) (B:=2^(d+23)+1) (by omega)
  rw [Nat.add_sub_cancel] at h
  rw [total,track (by omega),all_scores,h]

end CollatzMarks.LocalFloor
