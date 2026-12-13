import CollatzMarks.Fourth.Census

/-! Feed the new exclusions back into the ordinary conjecture.
Even the best parent still has 122 choices of the upper six trits. -/
namespace CollatzMarks.Fourth
open Finset Thin LocalFloor Across MovingCut SievePath
variable {a d n : ℕ}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
set_option Elab.async false in
private theorem bound4 :
    ∀ t ∈ List.range 2187, TernaryCandidate t →
      (height4 t ≤ 607 ∨ ∀ i ∈ rows, useBoth i=true ∨
        Route.survivingColumn (Refined.row i) t=false) := by decide +kernel

theorem maximum {x : Label} (mem : x ∈ live) : height (useBoth x.1) x.2 ≤ 607 := by
  cases arm : useBoth x.1
  · obtain ⟨⟨row,small⟩,ok⟩ := (LocalFloor.member _).mp (mem_sdiff.mp mem).1
    have rem : TernaryCandidate x.2 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    apply (bound4 _ (List.mem_range.mpr small) rem).resolve_right
    intro bad
    simpa [ok,arm] using bad x.1 row
  have old := MovingCut.upper mem
  rw [arm] at old
  exact old.trans (by decide : 591 ≤ 607)

theorem attained : key 166697 ∈ live ∧
    height (useBoth (key 166697).1) (key 166697).2 = 607 := by
  refine ⟨(LocalFloor.read _).mpr ?_,by decide +kernel⟩
  unfold Refined.Candidate
  decide +kernel

theorem residual4 (ok : key a ∈ live) (t d : ℕ) :
    ∃ j < 729, label (start a (t+2^d*j)) ∈ left4 := by
  have low := maximum ok
  have remain : ∃ i < 729, cell4 (key a,i)=false := by
    by_contra! no
    have all (i : ℕ) (lt : i<729) : cell4 (key a,i)=true := by simpa using no i lt
    rw [size] at low
    have eq := sum_congr (show range 729=range 729 from rfl)
      (fun i hi => congrArg Bool.toNat (all i (mem_range.mp hi)))
    rw [eq] at low
    simp at low
  obtain ⟨i,small,bad⟩ := remain
  obtain ⟨j,⟨lt,eq⟩,_⟩ := permute a t d i small
  refine ⟨j,lt,mem_sdiff.mpr ⟨(grid_iff _).mpr (by rw [fixed];exact ok),?_⟩⟩
  intro yes
  have h := (mem_filter.mp yes).2
  rw [label,fixed,eq,bad] at h
  contradiction

def remains4 (a d t : ℕ) :=
  label (start a t) ∈ left4 ∧ start a (t%2^d) ∈ ClockGap.remainingCells d

theorem any_depth4 (low : a < 4478976) (ok : key a ∈ live) (d : ℕ) :
    ∃ k < 729*2^d, remains4 a d k := by
  obtain ⟨v,small,pass⟩ := ClockGap.each_parent low ok d
  obtain ⟨j,limit,openCell⟩ := residual4 ok v d
  have high := Nat.mul_le_mul_left (2^d) (show j+1 ≤ 729 from limit)
  rw [Nat.mul_succ,Nat.mul_comm (2^d) 729] at high
  exact ⟨_,by omega,openCell,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]; exact pass⟩

theorem least4 (bad : LeastFailingReturn n) : label n ∈ left4 := by
  refine (survives4 n).mpr ⟨keeps_minimum bad,?_⟩
  rintro ⟨p,lt,m,i,_,j,hit,_⟩
  exact bad.no_smaller_meeting lt m ⟨i,j,hit.symm⟩

theorem coverage4 : CollatzTarget ↔ ∀ a < 4478976, key a ∈ live →
    ∀ t, ∃ d, ¬remains4 a d t := by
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
  by_cases yes : By (start a t) 4
  · obtain ⟨p,lt,m,i,_,j,go,_⟩ := yes
    exact .inr ⟨p,lt,m,i,j,go.symm⟩
  have mem := (survives4 _).mpr ⟨liveA,yes⟩
  rw [fixed] at liveA
  obtain ⟨d,no⟩ := leave a small liveA t
  exact Across.wins_early (d:=d) small liveA (fun yes => no ⟨mem,yes.2⟩)

end CollatzMarks.Fourth
