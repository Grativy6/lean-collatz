import CollatzMarks.MovingCut.Modulus

/-! Intersect the three-tick test with the previous clock and
prefix tests on the same input. Every parent still has a passing
refinement at any prescribed finite binary depth. -/
namespace CollatzMarks.MovingCut
open Finset Thin LocalFloor Across
variable {a t d n : ℕ}

theorem residual (ok : key a ∈ live) (t d : ℕ) :
    ∃ j < 729, label (start a (t+2^d*j)) ∈ left := by
  have low := upper ok
  have remain : ∃ i < 729, cell true (key a,i)=false := by
    by_contra! no
    have all (i : ℕ) (lt : i<729) : signal (useBoth (key a).1) (key a).2 i=true := by
      have h := no i lt
      simpa [cell] using h
    rw [total] at low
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

def remains (a d t : ℕ) :=
  label (start a t) ∈ left ∧ start a (t%2^d) ∈ ClockGap.remainingCells d

theorem any_depth (low : a < 4478976) (ok : key a ∈ live) (d : ℕ) :
    ∃ k < 729*2^d, remains a d k := by
  obtain ⟨v,small,pass⟩ := ClockGap.each_parent low ok d
  obtain ⟨j,limit,openCell⟩ := residual ok v d
  have high := Nat.mul_le_mul_left (2^d) (show j+1 ≤ 729 from limit)
  rw [Nat.mul_succ,Nat.mul_comm (2^d) 729] at high
  exact ⟨_,by omega,openCell,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]; exact pass⟩

theorem return_of_three (yes : By n 3) : LocalFloor.Return n := by
  obtain ⟨p,low,mark,i,_,j,go,_⟩ := yes
  exact ⟨p,low,mark,i,j,go.symm⟩

theorem least (bad : LeastFailingReturn n) : label n ∈ left := by
  refine (survives n).mpr ⟨keeps_minimum bad,fun h => ?_⟩
  obtain ⟨p,low,mark,go⟩ := return_of_three h
  exact bad.no_smaller_meeting low mark go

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
  by_cases hit : By (start a t) 3
  · exact .inr (return_of_three hit)
  have mem := (survives _).mpr ⟨liveA,hit⟩
  rw [fixed] at liveA
  obtain ⟨d,no⟩ := leave a small liveA t
  exact Across.wins_early (d:=d) small liveA (fun yes => no ⟨mem,yes.2⟩)

end CollatzMarks.MovingCut
