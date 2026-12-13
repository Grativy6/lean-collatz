import CollatzMarks.LocalFloor.Families

/-! Count the four removed parents on the original grid.
Keep each parent as its two coordinates throughout the calculation. -/
namespace CollatzMarks.LocalFloor
open Finset SievePath
variable {n a : ℕ}

abbrev Label := ℕ × ℕ

def key (n : ℕ) : Label := (n%2048,n%2187)

private theorem product (ds : List ℕ) (m : ℕ) (f : ℕ → ℕ)
    (p : ℕ → ℕ → Bool) (distinct : ds.Nodup) :
    (∑ x ∈ ds.toFinset ×ˢ range m with p x.1 x.2 = true, f x.1) =
    (ds.map fun i => (List.range m).countP (p i) * f i).sum := by
  rw [sum_filter,sum_product,List.sum_toFinset _ distinct]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [List.countP_eq_length_filter]
  rw [←List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_filter,List.toFinset_range,←sum_filter,sum_const,smul_eq_mul]

/-- Only membership and sums by row need to be exposed to clients.
Expanding the full Cartesian product during reduction is unnecessary. -/
private theorem build (ds : List ℕ) (m : ℕ) (p : ℕ → ℕ → Bool) (distinct : ds.Nodup) :
    ∃ s : Finset Label, (∀ x, x∈s ↔ (x.1∈ds ∧ x.2<m) ∧ p x.1 x.2=true) ∧
      (∀ f : ℕ → ℕ, (∑ x∈s, f x.1)=(ds.map fun i => (List.range m).countP (p i)*f i).sum) := by
  refine ⟨(ds.toFinset ×ˢ range m).filter (fun x => p x.1 x.2 = true),?_,
    fun f => product ds m f p distinct⟩
  intro x
  rw [mem_filter,mem_product,List.mem_toFinset,mem_range]

private theorem table :
    ∃ s : Finset Label, (∀ x, x∈s ↔ (x.1∈rows ∧ x.2<2187) ∧
      Route.survivingColumn (Refined.row x.1) x.2=true) ∧
      (∀ f : ℕ → ℕ, (∑ x∈s, f x.1)=(rows.map fun i => Route.columnCount (Refined.row i)*f i).sum) :=
  build rows 2187 (fun i => Route.survivingColumn (Refined.row i)) (List.nodup_range.filter _)

noncomputable def old := Classical.choose table

theorem member (x : Label) : x∈old ↔
    (x.1∈rows ∧ x.2<2187) ∧ Route.survivingColumn (Refined.row x.1) x.2=true :=
  (Classical.choose_spec table).1 x

def deleted : Finset Label := {(217,2183),(1281,2183),(337,1091),(1785,2183)}

noncomputable def live := old \ deleted

theorem original (n : ℕ) : key n∈old ↔ Refined.Candidate n := by
  rw [member,rows,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨⟨⟨_,dy⟩,_⟩,ok⟩
    exact ⟨of_decide_eq_true dy,ok⟩
  intro c
  exact ⟨⟨⟨Nat.mod_lt n (by decide),decide_eq_true c.1⟩,Nat.mod_lt n (by decide)⟩,c.2⟩

theorem removed (n : ℕ) : key n∈deleted ↔ covered n := by
  simp only [key,covered,deleted,mem_insert,mem_singleton,Prod.mk.injEq]
  tauto

theorem old_four :
    key 680153∈old ∧ key 1502465∈old ∧ key 1632593∈old ∧ key 4249337∈old := by
  simp only [original,Refined.Candidate]
  decide +kernel

theorem included : deleted ⊆ old := by
  have h := old_four
  change (217,2183)∈old ∧ (1281,2183)∈old ∧ (337,1091)∈old ∧ (1785,2183)∈old at h
  intro x yes
  simp only [deleted,mem_insert,mem_singleton] at yes
  rcases yes with rfl|rfl|rfl|rfl <;> tauto

theorem coordinates {x : Label} (h : x∈old) :
    ∃! n, n<4478976 ∧ key n=x := by
  rw [member,rows,List.mem_filter,List.mem_range] at h
  obtain ⟨d,t⟩ := x
  simpa only [key,Prod.mk.injEq] using unique_paired_residue h.1.1.1 h.1.2

theorem read (n : ℕ) : key n∈live ↔ Refined.Candidate n ∧ ¬covered n := by
  rw [live,mem_sdiff,original,removed]

theorem keeps_minimum (bad : LeastFailingReturn n) : key n∈live :=
  (read n).mpr ⟨Refined.least_is_candidate bad,fun yes => excludes yes bad⟩

theorem oldSum (f : ℕ → ℕ) :
    (∑ x∈old, f x.1)=(rows.map fun i => Route.columnCount (Refined.row i)*f i).sum :=
  (Classical.choose_spec table).2 f

theorem old_count : old.card=44074 := by
  have h := oldSum (fun _ => 1)
  rw [sum_const,smul_eq_mul,Nat.mul_one] at h
  simp only [Nat.mul_one] at h
  rw [h]
  simpa only [Route.countGrid,rows,List.map_map,Function.comp_def] using Refined.remaining_addresses

theorem count : live.card=44070 := by
  rw [live,card_sdiff_of_subset included,old_count,show deleted.card=4 by decide]

end CollatzMarks.LocalFloor
