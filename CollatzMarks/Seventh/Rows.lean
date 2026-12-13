import CollatzMarks.Seventh.Size

/-! Group the old grid by its column tests and its arm. The
sixteen representative rows below are recomputed in the kernel. -/
namespace CollatzMarks.Seventh
open Finset LocalFloor SievePath

abbrev Bill := ℕ × ℕ
def fee (k : Arm) (r : ℕ) : Bill :=
  (height k r,if height k r>0 then 1 else 0)

def rowCost (k : Arm) (r : List (ℕ × ℕ)) : Bill :=
  (((List.range 2187).filter (Route.survivingColumn r)).map (fee k)).sum

def entries : List (ℕ × Bill) :=
  [(1,0,0), (9,0,0), (41,19018,426), (49,0,0), (125,14463,264),
   (217,18802,411), (225,19169,436), (253,0,0), (257,0,0), (337,18822,413),
   (729,0,0), (1021,14475,265), (1025,19168,435), (1281,18952,421),
   (1361,19017,426), (2037,19151,260)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 50000000 in
set_option Elab.async false in
private theorem values : ∀ e ∈ entries, rowCost (arm e.1) (Refined.row e.1)=e.2 := by
  intro e he
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst e; as_aux_lemma => decide +kernel

def group (i : ℕ) := (arm i,Refined.row i)
def summary (i : ℕ) : Bill :=
  match entries.find? (fun e => decide (group e.1 = group i)) with
  | some e => e.2
  | none => rowCost (arm i) (Refined.row i)

private theorem cached (i : ℕ) : summary i=rowCost (arm i) (Refined.row i) := by
  unfold summary
  split
  · next e h =>
    have eq : group e.1=group i :=
      of_decide_eq_true (List.find?_some (p:=fun a : ℕ × Bill => decide (group a.1 = group i)) h)
    obtain ⟨bit,col⟩ := Prod.mk.inj eq
    rw [←bit,←col]
    exact (values e (List.mem_of_find?_eq_some h)).symm
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9000000 in
private theorem subtotal : (rows.map summary).sum=(1539074,33827) := by decide +kernel

theorem net : (∑ x ∈ live, fee (arm x.1) x.2)=(1538857,33823) := by
  have all : (∑ x ∈ old, fee (arm x.1) x.2)=(1539074,33827) := by
    have eq : old = (rows.toFinset ×ˢ range 2187).filter
        (fun x => Route.survivingColumn (Refined.row x.1) x.2=true) := by
      ext x
      rw [LocalFloor.member,mem_filter,mem_product,List.mem_toFinset,mem_range]
    have shape (i : ℕ) :
        (∑ j ∈ range 2187, if Route.survivingColumn (Refined.row i) j=true
          then fee (arm i) j else 0) = summary i := by
      rw [cached,rowCost,←sum_filter]
      rw [←List.sum_toFinset _ (List.nodup_range.filter _),List.toFinset_filter,List.toFinset_range]
    rw [eq,sum_filter,sum_product,←subtotal,←List.sum_toFinset _ (show rows.Nodup from
      List.nodup_range.filter _)]
    exact sum_congr rfl (fun i _ => shape i)
  have gone : (∑ x ∈ deleted, fee (arm x.1) x.2)=(217,4) := by
    rw [deleted,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
    decide +kernel
  have h := sum_sdiff (f:=fun x : Label => fee (arm x.1) x.2) included
  rw [gone,all] at h
  apply add_right_cancel (b:=((217,4) : Bill))
  exact h.trans (by decide)

end CollatzMarks.Seventh
