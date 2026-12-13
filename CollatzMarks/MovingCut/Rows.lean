import CollatzMarks.MovingCut.Cells

/-! Cache by the actual column filter and the row's low three
bits. The second coordinate changes the third-tick answer. -/
namespace CollatzMarks.MovingCut
open SievePath LocalFloor Finset

abbrev Fees := ℕ × ℕ × ℕ × ℕ

def fees (arm : Bool) (x : ℕ) : Fees :=
  (high false x, high arm x, if high false x > 0 then 1 else 0,
    if high arm x > 0 then 1 else 0)

def rowResult (arm : Bool) (r : List (ℕ × ℕ)) : Fees :=
  (((List.range 2187).filter (Route.survivingColumn r)).map (fees arm)).sum

def samples : List (ℕ × Fees) :=
  [(1,0,0,0,0), (41,10120,10120,284,284), (125,4920,14447,139,264),
   (217,10118,10118,282,282), (253,0,0,0,0), (257,0,0,0,0),
   (337,9926,9926,271,271), (1021,4921,14459,140,265),
   (1025,10120,10120,284,284), (2037,4919,13642,138,250)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
set_option Elab.async false in
theorem samples_ok : ∀ e ∈ samples, rowResult (useBoth e.1) (Refined.row e.1)=e.2 := by
  intro e he
  simp only [samples,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h|h|h|h|h|h|h|h|h|h
  all_goals subst e; as_aux_lemma => decide +kernel

def code (i : ℕ) := (useBoth i,Refined.row i)
def cached (i : ℕ) : Fees :=
  match samples.find? (fun e => code e.1 == code i) with
  | some e => e.2
  | none => rowResult (useBoth i) (Refined.row i)

theorem lookup (i : ℕ) : cached i=rowResult (useBoth i) (Refined.row i) := by
  unfold cached
  split
  · next e h =>
    have eq : code e.1=code i :=
      eq_of_beq (List.find?_some (p:=fun a : ℕ × Fees => code a.1 == code i) h)
    obtain ⟨arm,col⟩ := Prod.mk.inj eq
    rw [←arm,←col]
    exact (samples_ok e (List.mem_of_find?_eq_some h)).symm
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9000000 in
theorem row_counts : (rows.map cached).sum=(787761,882249,22104,23341) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
set_option Elab.async false in
theorem maxima :
    ∀ t ∈ List.range 2187, TernaryCandidate t →
      ((high false t ≤ 591 ∨ ∀ i ∈ rows, useBoth i=true ∨
        Route.survivingColumn (Refined.row i) t=false) ∧
       (high true t ≤ 591 ∨ ∀ i ∈ rows, useBoth i=false ∨
        Route.survivingColumn (Refined.row i) t=false)) := by decide +kernel

end CollatzMarks.MovingCut
