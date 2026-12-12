import CollatzMarks.IntervalMap.Table

/-! Compare three resources on the very same initial 17 offsets.
The test always covers the smaller row, in the direction needed to
move an arbitrary successful position back to the supplied row. -/
namespace CollatzMarks.IntervalMap.Trial
open Reverse

def Earlier (h : ℕ) := ∃ s, 0<s ∧ s<27 ∧ ∃ A B, B<A ∧ Transfer (row 27) (row s) A B h
def Slide (h : ℕ) := ∃ s, 0<s ∧ s<27 ∧ Transfer (row 27) (row s) 4 3 h

private theorem ordered {A B : ℕ} (_drop : B<A) (ratio : A*2=B*3) :
    RateEq A B 18 16 18 0 1 ∧ RateEq A B 17 15 17 0 1 := by
  norm_num [RateEq];omega

private theorem match18 (y : ℕ) (a : 10≤y) (b : y≤30) :
    ∃ x ∈ row 27, (collatzStep^[16]) x=(collatzStep^[18]) y ∧
      oddMoves x 16+1=oddMoves y 18+0 := by
  interval_cases y <;> decide +kernel

theorem eighteen {s A B : ℕ} (drop : B<A) (lo : 0<s) (hi : s<27) :
    Transfer (row 27) (row s) A B 18 ↔ 10≤s ∧ s≤14 ∧ A*2=B*3 := by
  refine ⟨fun ok => forced ok drop lo hi,?_⟩
  rintro ⟨a,b,ratio⟩ y hy
  rw [member] at hy
  obtain ⟨x,hx,ok⟩ := match18 y (by omega) (by omega)
  exact ⟨x,hx,(at_limit (by omega) (by omega) le_rfl (.inr rfl)
    (ordered drop ratio).1).mpr ok⟩

theorem earliest (h : ℕ) : Earlier h ↔ 18≤h := by
  constructor
  · rintro ⟨s,lo,hi,A,B,drop,ok⟩
    by_contra! early
    obtain ⟨l,r,ratio⟩ := forced (ok.mono (by omega)) drop lo hi
    obtain ⟨x,hx,e⟩ := ok 14 (member.mpr (by omega))
    have test := (at_limit (by omega) (by omega) le_rfl (.inr rfl)
      (ordered drop ratio).2).mp (e.mono (by omega))
    have none : ¬∃ x ∈ row 27, (collatzStep^[15]) x=(collatzStep^[17]) 14 ∧
        oddMoves x 15+1=oddMoves 14 17+0 := by decide +kernel
    exact none ⟨x,hx,test⟩
  intro large
  have ok : Transfer (row 27) (row 10) 3 2 18 :=
    (eighteen (by decide) (by decide) (by decide)).mpr (by decide)
  exact ⟨10,by decide,by decide,3,2,by decide,ok.mono large⟩

private theorem test43 (s b : ℕ) : Transfer (row 27) (row s) 4 3 (b+3) ↔
    ∀ y ∈ row s, ∃ x ∈ row 27, (collatzStep^[b+3]) x=(collatzStep^[b]) y ∧
      oddMoves x (b+3)=oddMoves y b+1 := by
  unfold Transfer
  refine forall_congr' fun y => forall_congr' fun _ => exists_congr fun x => and_congr_right fun _ => ?_
  exact edge_iff (by decide) (by rfl : Ratio 4 3 1) rfl

theorem slide_iff (h : ℕ) : Slide h ↔ 24≤h := by
  constructor
  · rintro ⟨s,lo,hi,ok⟩
    by_contra! early
    have test := (test43 s 20).mp (ok.mono (by omega))
    by_cases le : s≤14
    · have reject : ¬∃ x ∈ row 27, (collatzStep^[23]) x=(collatzStep^[20]) 14 ∧
          oddMoves x 23=oddMoves 14 20+1 := by decide +kernel
      exact reject (test 14 (member.mpr (by omega)))
    have reject : ¬∃ x ∈ row 27, (collatzStep^[23]) x=(collatzStep^[20]) 27 ∧
          oddMoves x 23=oddMoves 27 20+1 := by decide +kernel
    exact reject (test 27 (member.mpr (by omega)))
  intro le
  have ok : Transfer (row 27) (row 10) 4 3 24 :=
    (test43 10 21).mpr (by decide +kernel)
  exact ⟨10,by decide,by decide,ok.mono le⟩

theorem anchored (h : ℕ) : (∃ A B, B<A ∧ Transfer (row 27) (row 27) A B h) ↔ 112≤h := by
  have positive : ∀ x ∈ row 27, 0<x := fun x hx => lt_of_lt_of_le (by decide : 0<27) (member.mp hx).1
  have mem : 27 ∈ row 27 := member.mpr (by decide)
  have known : ∃ y ∈ row 27, ReachesOne y := ⟨27,mem,111,by decide +kernel⟩
  constructor
  · rintro ⟨A,B,drop,ok⟩
    obtain ⟨d,pos,_,le,loop⟩ := (classify positive known drop).mp ok
    by_contra! early
    have h0 := (loop 27 mem).iter (108-(h-3*d))
    rw [←Function.iterate_add_apply,show 108-(h-3*d)+(h-3*d)=108 by omega] at h0
    exact (by decide +kernel : ¬Loop ((collatzStep^[108]) 27)) h0
  intro le
  have entry : ∀ x ∈ row 27, Loop ((collatzStep^[109]) x) := by decide +kernel
  have ok := (same_window positive (by decide : 0<4) (by decide : 0<1)
    (by rfl : Ratio 4 3 1) (by rfl : 112=109+3*1)).mpr entry
  exact ⟨4,3,by decide,ok.mono le⟩

end CollatzMarks.IntervalMap.Trial
