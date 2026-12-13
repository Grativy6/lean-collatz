import CollatzMarks.Seventh.Exit

/-! For the parent 231413 compare the same 126 lifted classes
at each price. Keep a coarse class only if some lift still misses. -/
namespace CollatzMarks.Seventh
open VisitRay Thin Finset
variable {s j k : ℕ}

def pairs := indices.toFinset ×ˢ range 9
def atPrice (p : ℕ) := pairs.filter fun x => firstPrice x.1 x.2=p

theorem distribution :
    pairs.card=126 ∧ (atPrice 13).card=9 ∧ (atPrice 14).card=9 ∧
    (atPrice 0).card=108 ∧ ((atPrice 0).image Prod.fst).card=13 := by
  decide +kernel

theorem survives_at_price (s j : ℕ) :
    (s,j) ∈ atPrice 0 ↔ s<729 ∧ j<9 ∧ ¬By (branch s j) 14 7 := by
  rw [atPrice,mem_filter,pairs,mem_product,List.mem_toFinset,mem_range]
  constructor
  · rintro ⟨⟨mem,le⟩,zero⟩
    have small := (by decide +kernel : ∀ i ∈ indices, i<729) s mem
    exact ⟨small,le,fun h => (costs mem j).2.mp h zero⟩
  rintro ⟨small,le,no⟩
  have mem := (at14 (s+729*j)).mp no
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,
    Nat.add_mul_div_left _ _ (by decide : 0<729),Nat.div_eq_of_lt small,zero_add] at mem
  exact ⟨⟨mem.1,le⟩,mem.2⟩

theorem remaining_indices (s : ℕ) (small : s<729) :
    (∃ k, ¬By (branch s k) 14 7) ↔ s∈indices ∧ s≠361 := by
  constructor
  · rintro ⟨k,miss⟩
    have mem := (at14 (s+729*k)).mp miss
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small] at mem
    refine ⟨mem.1,?_⟩
    intro eq
    have h := mem.2
    rw [eq,firstPrice] at h
    split_ifs at h
    all_goals omega
  rintro ⟨mem,not361⟩
  have sample : ∀ i∈indices, i≠361 → ∃ u∈List.range 9, firstPrice i u=0 :=
    by decide +kernel
  obtain ⟨u,_,zero⟩ := sample _ mem not361
  exact ⟨u,fun h => (costs mem u).2.mp h zero⟩

/-- One extra whole refinement is excluded from least failure.
A refinement records the six higher trits, so no binary hypothesis
beyond the existing grid is added here. -/
def lone := (LocalFloor.key 231413,index 361)

theorem member : lone ∈ left := by
  have mem := (survives (start 231413 361)).mpr
    ⟨by rw [LocalFloor.fixed];exact peak.1, (fourteen _).mpr (by decide +kernel)⟩
  rw [Across.label,LocalFloor.fixed,slot] at mem
  exact mem

theorem smaller (n : ℕ) (h : Across.label n=lone) : By n 14 7 := by
  obtain ⟨keyEq,slotEq⟩ := Prod.mk.inj h
  have ok := (mem_sdiff.mp peak.1).1
  obtain ⟨a,⟨_,_⟩,one⟩ := LocalFloor.coordinates ok
  have same := one 231413 ⟨by decide,rfl⟩
  have rep : n%4478976 = 231413 := by
    rw [same]
    apply one
    refine ⟨Nat.mod_lt _ (by decide),?_⟩
    rw [←LocalFloor.fixed _ (n/4478976),show start (n%4478976) (n/4478976)=n from
      Nat.mod_add_div ..]
    exact keyEq
  have form : n = start 231413 (n/4478976) := by
    unfold start
    conv_rhs => lhs; rw [←rep]
    exact (Nat.mod_add_div ..).symm
  by_contra no
  change Across.suffix n = index 361 at slotEq
  rw [form,slot_iff _ _ (by decide : 361<729)] at slotEq
  rw [form] at no
  exact (remaining_indices 361 (by decide)).mp
    ⟨(n/4478976)/729,by
      have e : branch 361 ((n/4478976)/729) = start 231413 (n/4478976) := by
        rw [branch,←slotEq,Nat.mod_add_div]
      rwa [e]⟩ |>.2 rfl

theorem refined :
    (left.erase lone).card=30588172 ∧
    ∀ n, LeastFailingReturn n → Across.label n∈left.erase lone := by
  refine ⟨by rw [card_erase_of_mem member,additions.2],?_⟩
  intro n bad
  refine mem_erase.mpr ⟨?_,least bad⟩
  intro eq
  obtain ⟨p,lt,m,i,_,j,hit,_⟩ := smaller n eq
  exact bad.no_smaller_meeting lt m ⟨i,j,hit.symm⟩

end CollatzMarks.Seventh
