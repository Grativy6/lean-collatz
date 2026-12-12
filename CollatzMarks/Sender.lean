import CollatzMarks.Front

/-! Read a declared count of original offset trades backwards. The
decoder enumerates just Room B's two Return constructors. Arbitrary
connections between paths require the separate Crossing test. -/
namespace CollatzMarks.Roll
open Finset

def parents (w : ℕ) : Finset (ℕ × ℕ) :=
  match Origin.decode w with
  | none => ∅
  | some (n,r) =>
    (if n%24=7 ∧ 0<r then {(16*(n/24)+4,6+2*r)} else ∅) ∪
    (if n%108=67 then {(32*(n/108)+19,10+2*r)} else ∅)

theorem parents_iff (w q t : ℕ) : (q,t) ∈ parents w ↔ Return q t w := by
  rw [return_iff]
  unfold parents
  rcases h : Origin.decode w with _|⟨n,r⟩
  · simp
  · simp only [mem_union,Option.some.injEq,Prod.mk.injEq]
    rw [show (∃ n' r', (n=n' ∧ r=r') ∧ incoming n' r' q t) ↔ incoming n r q t by
      exact ⟨fun ⟨_,_,⟨rfl,rfl⟩,hit⟩ => hit,fun hit => ⟨n,r,⟨rfl,rfl⟩,hit⟩⟩]
    unfold incoming
    apply or_congr
    · split
      · simp only [mem_singleton,Prod.mk.injEq];omega
      next no => exact iff_of_false (notMem_empty _) (fun h => no ⟨h.1,h.2.1⟩)
    · split
      · simp only [mem_singleton,Prod.mk.injEq];omega
      next no => exact iff_of_false (notMem_empty _) (fun h => no h.1)

/-- Every row is an exact source and the elapsed ordinary time. -/
def senders (w : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => {(w,0)}
  | k+1 => (parents w).biUnion fun edge =>
      (senders edge.1 k).image fun prior => (prior.1,prior.2+edge.2)

theorem senders_iff {q k w d : ℕ} : (q,d) ∈ senders w k ↔ Chain q k d w := by
  induction k generalizing w d with
  | zero =>
    rw [senders,mem_singleton,Prod.mk.injEq]
    exact ⟨fun ⟨eq,clock⟩ => by subst w;subst d;exact .stay q,
      fun h => by cases h;exact ⟨rfl,rfl⟩⟩
  | succ k ih =>
    rw [senders,mem_biUnion]
    constructor
    · rintro ⟨⟨p,t⟩,edge,row⟩
      obtain ⟨⟨x,i⟩,earlier,hit⟩ := mem_image.mp row
      dsimp only at earlier hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hit
      exact (ih.mp earlier).snoc ((parents_iff _ _ _).mp edge)
    · intro h
      obtain ⟨p,i,t,chain,edge,rfl⟩ := h.last
      exact ⟨(p,t),(parents_iff _ _ _).mpr edge,mem_image.mpr ⟨(q,i),ih.mpr chain,rfl⟩⟩

theorem at_most_two (w k : ℕ) : (senders w k).card≤2 := by
  rw [←card_range 2]
  apply card_le_card_of_injOn (fun pair => pair.1%2)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))
  · rintro ⟨q,i⟩ hx ⟨p,j⟩ hy eq
    exact Prod.ext_iff.mpr ((senders_iff.mp hx).parity (senders_iff.mp hy) eq)

def screened (w k : ℕ) := (senders w k).filter fun pair => PairGate.active pair.1

theorem at_most_one (w k : ℕ) : (screened w k).card≤1 := by
  apply card_le_one.mpr
  rintro ⟨q,i⟩ hx ⟨p,j⟩ hy
  obtain ⟨x,a⟩ := mem_filter.mp hx
  obtain ⟨y,b⟩ := mem_filter.mp hy
  exact Prod.ext_iff.mpr ((senders_iff.mp x).screened (senders_iff.mp y) a b)

theorem sharp (k B : ℕ) : ∃ w, (senders w (k+1)).card=2 ∧
    ∀ a ∈ senders w (k+1), B≤a.1 ∧ ReachesOne (left a.1) ∧ ReachesOne (right a.1) := by
  obtain ⟨q,bq,p,bp,w,x,y,one,two,a,b,c,d⟩ := long_twins k B
  have eq : senders w (k+1) = {(q,10+8*k),(p,14+8*k)} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (senders_iff.mpr one) (singleton_subset_iff.mpr (senders_iff.mpr two))
    · have ne : (q,10+8*k)≠(p,14+8*k) := by rw [Ne,Prod.mk.injEq];omega
      rw [card_pair ne]
      exact at_most_two _ _
  refine ⟨w,?_,?_⟩
  · rw [eq,card_pair]
    rw [Ne,Prod.mk.injEq];omega
  · rw [eq]
    intro z hz
    rcases mem_insert.mp hz with rfl|second
    · exact ⟨bq,a,b⟩
    · obtain rfl := mem_singleton.mp second
      exact ⟨bp,c,d⟩

theorem read_ticket (depth : ℕ → ℕ) (k w : ℕ) :
    Front.Ticket depth k w ↔
      Outside w ∧ (0<k → Front.Lane w) ∧
        ∃ pair ∈ screened w k, Front.retained (depth pair.1) pair.1 := by
  unfold Front.Ticket
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨q,d,live,trace⟩
    exact ⟨(q,d),mem_filter.mpr ⟨senders_iff.mpr trace,live.1.1.1⟩,live⟩
  · rintro ⟨⟨q,d⟩,e,live⟩
    exact ⟨q,d,live,senders_iff.mp (mem_filter.mp e).1⟩

end CollatzMarks.Roll
