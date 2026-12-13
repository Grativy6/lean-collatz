import CollatzMarks.Fifth.Count

/-! Neither wave touches a previously untouched parent.
The largest number of excluded refinements is unchanged. -/
namespace CollatzMarks.Fifth
open Finset LocalFloor MovingCut Fourth
variable {x : Label} {i : ℕ}

def base (x : Label) := (range 729).filter fun j => cell4 (x,j)=true
def added (x : Label) := (range 729).filter fun j => (x,j)∈gain5 ∨ (x,j)∈gain6
def excluded (x : Label) := base x ∪ added x

theorem base_size (x : Label) : (base x).card = Fourth.height (useBoth x.1) x.2 := by
  rw [base,card_filter,Fourth.size]
  exact sum_congr rfl fun j _ => by simp [Bool.toNat]

private theorem belongs {ds : List ℕ} {m r : ℕ} (ok : (x,i)∈additions ds m r) :
    ∃ q ∈ ds, x.2=(5+12*q)%2187 ∧ i=q/729 ∧ x.1%m=r := by
  simp only [additions,List.mem_toFinset,List.mem_filter,List.mem_flatMap,
    beq_iff_eq,List.mem_map,leaf,Prod.mk.injEq] at ok
  obtain ⟨⟨b,⟨_,mod⟩,q,yes,eq,e⟩,_⟩ := ok
  exact ⟨q,yes,(congrArg Prod.snd eq).symm,e.symm,by rw [←eq];exact mod⟩

theorem at_most (x : Label) : (added x).card ≤ 16 := by
  let indices := ((fifthCodes++sixthCodes).map fun q => q/729).toFinset
  have sub : added x ⊆ indices := by
    intro i hi
    rcases (mem_filter.mp hi).2 with a|b
    · obtain ⟨q,mem,_,eq,_⟩ := belongs a
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,List.mem_append.mpr (.inl mem),eq.symm⟩)
    obtain ⟨q,mem,_,eq,_⟩ := belongs b
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,List.mem_append.mpr (.inr mem),eq.symm⟩)
  exact (card_le_card sub).trans (by unfold indices;decide +kernel)

private theorem low5 : ∀ q ∈ fifthCodes,
    0 < high true ((5+12*q)%2187) ∧ high true ((5+12*q)%2187) ≤ 11 := by decide +kernel

theorem previous (h : (added x).Nonempty) : 0 < (base x).card ∧ (base x).card ≤ 11 := by
  obtain ⟨i,hi⟩ := h
  rw [base_size]
  rcases (mem_filter.mp hi).2 with a|b
  · obtain ⟨q,mem,col,_,mod⟩ := belongs a
    have arm : useBoth x.1=true := decide_eq_true (by omega)
    rw [col,arm]
    exact low5 q mem
  obtain ⟨q,mem,col,_,mod⟩ := belongs b
  have arm : useBoth x.1=false := decide_eq_false (by omega)
  simp only [sixthCodes,List.mem_singleton] at mem
  rw [col,arm,mem]
  decide +kernel

theorem peak (ok : x∈live) : (excluded x).card ≤ 607 := by
  rcases (added x).eq_empty_or_nonempty with e|h
  · rw [excluded,e,union_empty,base_size]
    exact Fourth.maximum ok
  exact (card_union_le ..).trans ((Nat.add_le_add (previous h).2 (at_most x)).trans (by decide))

theorem sharp : key 166697 ∈ live ∧ (excluded (key 166697)).card=607 := by
  obtain ⟨ok,eq⟩ := Fourth.attained
  have h := card_le_card (show base (key 166697) ⊆ excluded (key 166697) from subset_union_left)
  rw [base_size,eq] at h
  exact ⟨ok,Nat.le_antisymm (peak ok) h⟩

theorem same_parents :
    (live.filter fun x => 0 < (excluded x).card) = touched4 := by
  ext x
  rw [touched4,mem_filter,mem_filter,←base_size]
  apply and_congr_right
  intro _
  constructor
  · intro pos
    rcases (added x).eq_empty_or_nonempty with e|h
    · rwa [excluded,e,union_empty] at pos
    exact (previous h).1
  exact fun h => h.trans_le (card_le_card subset_union_left)

end CollatzMarks.Fifth
