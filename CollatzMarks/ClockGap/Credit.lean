import CollatzMarks.ClockGap.Cut

/-! Insert only the new sites when their last required bit
becomes visible. This count never charges a prefix twice. -/
namespace CollatzMarks.ClockGap
open Finset Thin LocalFloor
variable {d n : ℕ}

noncomputable def inherited (d : ℕ) := (grid (d+1)).filter (paid d)
noncomputable def arriving (d : ℕ) := clearCells (d+1) \ inherited d

theorem old_subset (d : ℕ) : inherited d ⊆ clearCells (d+1) := by
  intro n h
  obtain ⟨ok,g,mem,le,eq⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨ok,g,mem,le.trans (by omega),eq⟩

theorem entry_site {g : Ticket} (yes : g∈tickets) (height : g.depth=d+1) :
    site g∈arriving d := by
  obtain ⟨_,lo,pass,_,_,_⟩ := valid_tickets g yes
  rw [height] at lo pass
  have here : key (site g)∈live := by rw [site,fixed];exact current
  have keep : site g∈grid (d+1) := mem_filter.mpr
    ⟨mem_range.mpr lo,here,pass⟩
  have bit : site g%period g.depth=site g := by rw [height,Nat.mod_eq_of_lt lo]
  apply mem_sdiff.mpr
  refine ⟨mem_filter.mpr ⟨keep,g,yes,height.le,bit⟩,?_⟩
  intro h
  obtain ⟨_,w,hw,le,matchw⟩ := mem_filter.mp h
  have := unique_ticket yes hw bit matchw
  subst w;omega

theorem new_site (ok : n∈arriving d) :
    ∃ g∈tickets, g.depth=d+1 ∧ site g=n := by
  obtain ⟨a,no⟩ := mem_sdiff.mp ok
  obtain ⟨kept,g,mem,le,eq⟩ := mem_filter.mp a
  have old : ¬g.depth≤d := fun h => no (mem_filter.mpr ⟨kept,g,mem,h,eq⟩)
  have height : g.depth=d+1 := by omega
  rw [height,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp kept).1)] at eq
  exact ⟨g,mem,height,eq.symm⟩

def credit (B t r : ℕ) :=
  (tickets.map fun g => if g.depth=t ∧ g.phase=r then B^g.score else 0).sum

theorem opening (B d r : ℕ) :
    bucket B (11+d+1) (arriving d) r=credit B (d+1) r := by
  rw [credit,←List.sum_toFinset _ (by decide : tickets.Nodup),bucket,sum_filter]
  symm
  simp_rw [ite_and]
  rw [←sum_filter]
  apply sum_bij (fun g _ => site g)
  · intro g h
    rw [mem_filter,List.mem_toFinset] at h
    exact entry_site h.1 h.2
  · intro g h w k eq
    rw [mem_filter,List.mem_toFinset] at h k
    have a := (valid_tickets g h.1).2.1
    have b := (valid_tickets w k.1).2.1
    exact unique_ticket h.1 k.1 (Nat.mod_eq_of_lt a) (by rw [eq,Nat.mod_eq_of_lt b])
  · intro n h
    obtain ⟨g,mem,depth,eq⟩ := new_site h
    exact ⟨g,mem_filter.mpr ⟨List.mem_toFinset.mpr mem,depth⟩,eq⟩
  intro g h
  rw [mem_filter,List.mem_toFinset] at h
  obtain ⟨_,_,_,digit,score,_⟩ := valid_tickets g h.1
  rw [Nat.add_assoc,←h.2,digit,score]

end CollatzMarks.ClockGap
