import CollatzMarks.Across.Cells

/-! Sum direct coverage across the original rows. Each cached
entry is checked against the actual column filter. -/
namespace CollatzMarks.Across
open SievePath LocalFloor Finset

abbrev Stats := ℕ × ℕ × ℕ × ℕ

def stats (x : ℕ) : Stats :=
  (height x, if height x > 0 then 1 else 0,
    if x=137 then 1 else 0, if x=59 then 1 else 0)

def rowTotal (r : List (ℕ × ℕ)) : Stats :=
  (((List.range 2187).filter (Route.survivingColumn r)).map stats).sum

def samples : List (ℕ × Stats) :=
  [(1,0,0,0,0), (41,10104,278,1,1), (125,4918,138,1,0), (217,10103,277,1,1),
   (253,0,0,0,0), (257,0,0,0,0), (337,9910,265,1,0), (1021,4919,139,1,1),
   (1025,10104,278,1,1), (2037,4918,138,1,1)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
set_option Elab.async false in
theorem sample_total : ∀ e ∈ samples, rowTotal (Refined.row e.1)=e.2 := by
  intro e he
  simp only [samples,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h|h|h|h|h|h|h|h|h|h
  all_goals subst e; as_aux_lemma => decide +kernel

def cached (r : List (ℕ × ℕ)) : Stats :=
  match samples.find? (fun e => Refined.row e.1 == r) with
  | some e => e.2
  | none => rowTotal r

theorem lookup (r : List (ℕ × ℕ)) : cached r=rowTotal r := by
  unfold cached
  split
  · next e h =>
    have hit : Refined.row e.1 = r := eq_of_beq (List.find?_some
      (p := fun a : ℕ × Stats => Refined.row a.1 == r) h)
    rw [←hit]
    exact (sample_total e (List.mem_of_find?_eq_some h)).symm
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem table_total :
    (rows.map fun i => cached (Refined.row i)).sum=(786577,21660,83,75) :=
  by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem best :
    ∀ t ∈ List.range 2187, TernaryCandidate t →
      (height t ≤ 591 ∧ (height t=591 ↔ t=137)) ∨
      ∀ i ∈ rows, Route.survivingColumn (Refined.row i) t=false := by decide +kernel

end CollatzMarks.Across
