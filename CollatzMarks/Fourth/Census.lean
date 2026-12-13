import CollatzMarks.Fourth.Pack

/-! Measure the union on the same refined grid as the first three
ticks. The low binary class tells which ternary tree to read. -/
namespace CollatzMarks.Fourth
open Finset Across LocalFloor SievePath MovingCut

def height (arm : Bool) (x : ℕ) := if arm then high true x else height4 x

theorem size (x : Label) :
    height (useBoth x.1) x.2 = ∑ u ∈ range 729, (cell4 (x,u)).toNat := by
  cases h : useBoth x.1
  · simpa only [height,cell4,h,Bool.false_eq_true,↓reduceIte] using total4 x.2
  simpa only [height,cell4,h,cell,Bool.true_and,↓reduceIte] using total true x.2

abbrev Totals := ℕ × ℕ
def fee (arm : Bool) (r : ℕ) : Totals :=
  (height arm r,if height arm r > 0 then 1 else 0)

def row4 (arm : Bool) (r : List (ℕ × ℕ)) : Totals :=
  (((List.range 2187).filter (Route.survivingColumn r)).map (fee arm)).sum

def entries : List (ℕ × Totals) :=
  [(1,0,0), (41,19017,426), (125,14447,264), (217,18801,411), (253,0,0),
   (257,0,0), (337,18822,413), (1021,14459,265), (1025,19016,425), (2037,13642,250)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
set_option Elab.async false in
private theorem values : ∀ e ∈ entries, row4 (useBoth e.1) (Refined.row e.1)=e.2 := by
  intro e he
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h|h|h|h|h|h|h|h|h|h
  all_goals subst e; as_aux_lemma => decide +kernel

def summary (i : ℕ) : Totals :=
  match entries.find? (fun e => code e.1 == code i) with
  | some e => e.2
  | none => row4 (useBoth i) (Refined.row i)

private theorem lookup4 (i : ℕ) : summary i=row4 (useBoth i) (Refined.row i) := by
  unfold summary
  split
  · next e h =>
    have eq : code e.1=code i :=
      eq_of_beq (List.find?_some (p:=fun a : ℕ × Totals => code a.1 == code i) h)
    obtain ⟨arm,col⟩ := Prod.mk.inj eq
    rw [←arm,←col]
    exact (values e (List.mem_of_find?_eq_some h)).symm
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9000000 in
private theorem subtotal : (rows.map summary).sum=(1531086,33667) := by decide +kernel

theorem net : (∑ x ∈ live, fee (useBoth x.1) x.2)=(1530869,33663) := by
  have all : (∑ x ∈ old, fee (useBoth x.1) x.2)=(1531086,33667) := by
    have eq : old = (rows.toFinset ×ˢ range 2187).filter
        (fun x => Route.survivingColumn (Refined.row x.1) x.2=true) := by
      ext x
      rw [LocalFloor.member,mem_filter,mem_product,List.mem_toFinset,mem_range]
    have shape (i : ℕ) :
        (∑ j ∈ range 2187, if Route.survivingColumn (Refined.row i) j=true
          then fee (useBoth i) j else 0) = summary i := by
      rw [lookup4,row4,←sum_filter]
      have nodup : (List.range 2187).Nodup := List.nodup_range
      rw [←List.sum_toFinset _ (nodup.filter _),List.toFinset_filter,List.toFinset_range]
    rw [eq,sum_filter,sum_product,←subtotal,←List.sum_toFinset _ (show rows.Nodup from
      List.nodup_range.filter _)]
    exact sum_congr rfl (fun i _ => shape i)
  have gone : (∑ x ∈ deleted, fee (useBoth x.1) x.2)=(217,4) := by
    rw [deleted,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
    decide +kernel
  have h := sum_sdiff (f:=fun x : Label => fee (useBoth x.1) x.2) included
  rw [gone,all] at h
  apply add_right_cancel (b:=((217,4) : Totals))
  exact h.trans (by decide)

noncomputable def touched4 := live.filter fun x => height (useBoth x.1) x.2>0

theorem counts :
    hits4.card=1530869 ∧ touched4.card=33663 := by
  have hits : hits4.card = ∑ x ∈ live, height (useBoth x.1) x.2 := by
    rw [hits4,card_filter,Across.grid,sum_product]
    refine sum_congr rfl ?_
    intro i _
    rw [size]
    exact sum_congr rfl (fun j _ => by simp [Bool.toNat])
  have h := net
  simp only [Prod.ext_iff,Prod.fst_sum,Prod.snd_sum,fee] at h
  simp only [hits,touched4,card_filter]
  exact h

theorem gains4 :
    (hits4 \ hits true).card=648630 ∧ left4.card=30596161 := by
  rw [card_sdiff_of_subset nested,left4,card_sdiff_of_subset
      (show hits4 ⊆ Across.grid from filter_subset _ _),Across.grid_count,counts.1,
      MovingCut.counts.2.1]
  decide

end CollatzMarks.Fourth
