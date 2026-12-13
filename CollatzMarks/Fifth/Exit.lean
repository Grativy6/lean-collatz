import CollatzMarks.Fifth.Parents

/-! The grid still describes the ordinary problem. Each fixed
binary depth has survivors under all the earlier filters too. -/
namespace CollatzMarks.Fifth
open Finset Thin LocalFloor Across MovingCut
variable {a n : ℕ}

theorem remaining (ok : key n ∈ live) :
    label n ∈ left6 ↔ suffix n ∉ excluded (key n) := by
  have small : suffix n ∈ range 729 := mem_range.mpr (Nat.mod_lt _ (by decide))
  have grid := (grid_iff _).mpr ok
  have old : label n ∈ Fourth.hits4 ↔ Fourth.cell4 (label n)=true := by
    rw [Fourth.hits4,mem_filter,and_iff_right grid]
  rw [left6,mem_sdiff,left5,mem_sdiff,Fourth.left4,mem_sdiff,and_iff_right grid,old,
    excluded,mem_union,base,added,mem_filter,mem_filter,and_iff_right small,and_iff_right small]
  have logical (u v w : Prop) : ((¬u ∧ ¬v) ∧ ¬w) ↔ ¬(u ∨ v ∨ w) := by clear * - u v w;tauto
  exact logical _ _ _

theorem residual (ok : key a ∈ live) (t d : ℕ) :
    ∃ j < 729, label (start a (t+2^d*j)) ∈ left6 := by
  obtain ⟨i,small,no⟩ : ∃ i < 729, i ∉ excluded (key a) := by
    by_contra! h
    have sub : range 729 ⊆ excluded (key a) := fun i hi => h i (mem_range.mp hi)
    have bad := (card_le_card sub).trans (peak ok)
    rw [card_range] at bad
    omega
  obtain ⟨j,⟨lt,eq⟩,_⟩ := permute a t d i small
  refine ⟨j,lt,(remaining (by rw [fixed];exact ok)).mpr ?_⟩
  rwa [eq,fixed]

def remains (a d t : ℕ) :=
  label (start a t) ∈ left6 ∧ start a (t%2^d) ∈ ClockGap.remainingCells d

theorem any_depth (low : a < 4478976) (ok : key a ∈ live) (d : ℕ) :
    ∃ k < 729*2^d, remains a d k := by
  obtain ⟨v,small,pass⟩ := ClockGap.each_parent low ok d
  obtain ⟨j,limit,openCell⟩ := residual ok v d
  have high := Nat.mul_le_mul_left (2^d) (show j+1 ≤ 729 from limit)
  rw [Nat.mul_succ,Nat.mul_comm (2^d) 729] at high
  exact ⟨_,by omega,openCell,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]; exact pass⟩

theorem least (bad : LeastFailingReturn n) : label n ∈ left6 := by
  refine (survives6 n).mpr ⟨keeps_minimum bad,?_⟩
  rintro ⟨p,lt,m,i,_,j,hit,_⟩
  exact bad.no_smaller_meeting lt m ⟨i,j,hit.symm⟩

theorem coverage : CollatzTarget ↔ ∀ a < 4478976, key a ∈ live →
    ∀ t, ∃ d, ¬remains a d t := by
  constructor
  · intro all a small ok t
    obtain ⟨d,out⟩ := ClockGap.coverage.mp all a small ok t
    exact ⟨d,fun yes => out yes.2⟩
  intro leave
  apply SievePath.conclude
  intro a small t cand _
  by_cases old : covered (start a t)
  · exact .inr (LocalFloor.smaller old)
  have liveA := (LocalFloor.read _).mpr ⟨cand,old⟩
  by_cases yes : By (start a t) 6
  · obtain ⟨p,lt,m,i,_,j,go,_⟩ := yes
    exact .inr ⟨p,lt,m,i,j,go.symm⟩
  have mem := (survives6 _).mpr ⟨liveA,yes⟩
  rw [fixed] at liveA
  obtain ⟨d,no⟩ := leave a small liveA t
  exact Across.wins_early (d:=d) small liveA (fun yes => no ⟨mem,yes.2⟩)

end CollatzMarks.Fifth
