import CollatzMarks.LocalFloor.Tags

/-! Count exactly the new children admitted to the clock proof at
each horizon. In the residue-aware grid this contributes a single
cell at depths 87, 90, 93, … and no other depth. -/
namespace CollatzMarks.LocalFloor
open Finset Thin Climbs
variable {k d t n B : ℕ}

noncomputable section
open scoped Classical

def marked (d : ℕ) := (grid d).filter (tag d)
def prior (d : ℕ) := (grid (d+1)).filter (tag d)
def fresh (d : ℕ) := marked (d+1) \ prior d

theorem prior_subset (d : ℕ) : prior d ⊆ marked (d+1) := by
  intro n hn
  obtain ⟨h,k,t,hi,le,hit,eq⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨h,k,t,hi,le.trans (by omega),hit,eq⟩

theorem timing (h : n∈fresh d) : ∃ k, 25≤k ∧ 3*k+12=d+1 := by
  obtain ⟨g,no⟩ := mem_sdiff.mp h
  obtain ⟨keep,k,t,hi,le,hit,rfl⟩ := mem_filter.mp g
  have low : ¬3*k+12≤d := fun lt => no (mem_filter.mpr ⟨keep,k,t,hi,lt,hit,rfl⟩)
  exact ⟨k,hi,by omega⟩

theorem new_cell (hi : 25≤k) (eq : 3*k+12=d+1) (hit : Home.test k 12 t)
    (small : t<2^(d+1)) : fresh d={Home.root t} := by
  ext n
  rw [mem_singleton]
  constructor
  · intro hn
    obtain ⟨g,no⟩ := mem_sdiff.mp hn
    obtain ⟨keep,l,v,h,le,other,rfl⟩ := mem_filter.mp g
    have low : ¬3*l+12≤d := fun lt => no (mem_filter.mpr ⟨keep,l,v,h,lt,other,rfl⟩)
    have same : l=k := by omega
    subst l
    have bound := mem_range.mp (mem_filter.mp keep).1
    have less : v<2^(d+1) := by unfold period Home.root at bound;omega
    have mods := (Home.same hit).mp other
    rw [eq] at mods
    rw [mods.eq_of_lt_of_lt less small]
  rintro rfl
  obtain ⟨a,b,_⟩ := passes_yet_met hi hit
  rw [eq] at b
  have keep : Home.root t∈grid (d+1) := by
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by unfold period Home.root;omega),a,b⟩
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨keep,(retained_tag hi hit).mpr (by omega)⟩,
    fun h => (show ¬3*k+12≤d by omega) ((retained_tag hi hit).mp (mem_filter.mp h).2)⟩

end

def deposit (B d r : ℕ) :=
  if 87≤d ∧ d%3=0 ∧ r=20 then B^(12+2*((d-12)/3)) else 0

theorem at_entry (B d r : ℕ) : bucket B (11+d+1) (fresh d) r = deposit B (d+1) r := by
  by_cases new : 87≤d+1 ∧ (d+1)%3=0
  · obtain ⟨k,hi,eq⟩ := (fresh_time _).mpr new
    obtain ⟨t,⟨lt,hit⟩,_⟩ := Home.unique k 12
    obtain ⟨cost,rem⟩ := endpoint (by omega : 4≤k) hit
    rw [bucket,new_cell hi eq hit (by rwa [←eq]),sum_filter,sum_singleton,
      Nat.add_assoc 11,←eq,rem,cost,deposit]
    have le : 87≤3*k+12 := by omega
    simp [le,show (3*k+12)%3=0 by omega,eq_comm]
  have empty : fresh d=∅ := eq_empty_iff_forall_notMem.mpr fun _ h =>
    new ((fresh_time _).mp (timing h))
  rw [deposit,if_neg (by tauto),empty];simp [bucket]

end CollatzMarks.LocalFloor
