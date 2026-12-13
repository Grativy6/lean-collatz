import CollatzMarks.Neighbor.Plans

/-! Compute the cost of removing an entire parent after earlier
finite-clock work. One component counts addresses and the other
counts only the refinements still open. -/
namespace CollatzMarks.Neighbor
open LocalFloor SievePath Finset

abbrev Totals := ℕ × ℕ

def charge (i r : ℕ) : Totals :=
  if picked (i,r) then (1,729 - Seventh.height (Seventh.arm i) r) else 0

def bill (i : ℕ) : Totals :=
  (((List.range 2187).filter (Route.survivingColumn (Refined.row i))).map (charge i)).sum

def vacant (i : ℕ) := i != 2037 && (alternatives i).isEmpty

private theorem skipped (i : ℕ) (v : vacant i=true) : bill i=0 := by
  simp only [vacant,Bool.and_eq_true,bne_iff_ne,List.isEmpty_iff] at v
  have cost : charge i=fun _ => 0 := by
    funext r
    simp [charge,picked,claimed,v.1,v.2,flagged]
  simp [bill,cost]

def group (i : ℕ) := (i==2037,Seventh.arm i,Refined.row i,alternatives i)

private theorem exchange {i j : ℕ} (eq : group i=group j) : bill i=bill j := by
  simp only [group,Prod.mk.injEq] at eq
  obtain ⟨arm,tag,col,cond⟩ := eq
  have h : i=2037 ↔ j=2037 := by rw [←beq_iff_eq,arm,beq_iff_eq]
  have cost : charge i=charge j := by
    funext r
    have same : picked (i,r) ↔ picked (j,r) := by simp only [picked,claimed,cond,h]
    unfold charge
    by_cases yes : picked (j,r)
    · rw [if_pos (same.mpr yes),if_pos yes,tag]
    rw [if_neg (mt same.mp yes),if_neg yes]
  rw [bill,bill,col,cost]

def entries : List (ℕ × Totals) :=
  [(2037,268,176221),(1361,18,12927),(1281,549,381269),(1081,17,12199),
   (729,0,0),(449,18,12927),(337,0,0),(257,0,0),(217,549,381419),
   (193,0,0),(185,0,0),(81,0,0)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 50000000 in
set_option Elab.async false in
private theorem values : ∀ e ∈ entries, bill e.1=e.2 := by
  intro e he
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst e; as_aux_lemma => decide +kernel

def summary (i : ℕ) : Totals :=
  if vacant i then 0 else
    match entries.find? (fun e => decide (group e.1=group i)) with
    | some e => e.2
    | none => bill i

theorem cached (i : ℕ) : summary i=bill i := by
  unfold summary
  split
  · exact (skipped _ ‹_›).symm
  split
  · next e h =>
    have eq : group e.1=group i :=
      of_decide_eq_true (List.find?_some (p:=fun a : ℕ × Totals => decide (group a.1=group i)) h)
    rw [←exchange eq]
    exact (values e (List.mem_of_find?_eq_some h)).symm
  rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem raw : (rows.map summary).sum=(1436,989161) := by decide +kernel

end CollatzMarks.Neighbor
