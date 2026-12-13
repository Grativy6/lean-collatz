import CollatzMarks.Climbs.Checkpoint

/-! The supplementary halving reading H = 12 has two answers
for the new length and excludes the old length. -/
namespace CollatzMarks.Climbs
open Entrance IntervalMap
variable {k n u q s t : ℕ}

theorem twelve : choices 12=[5,6] := by decide +kernel

theorem twelve_iff (hi : 2≤k) :
    opens k u 12 ↔ 3^(2*k-1)*u%8192=4703 := by
  change 3^(2*k+2)*u%8192=(4096+5)%8192 ↔ _
  rw [show 2*k+2=2*k-1+3 by omega,pow_add,Nat.mul_right_comm (3^_)]
  omega

theorem Site.twelve_starts (g : Site n k u 12 q) (odd : q%2=1) :
    (collatzStep^[5*k+15]) n=(collatzStep^[4*k+13]) (start u (2*k-2)) ∧
    (collatzStep^[5*k+15]) n=(collatzStep^[4*k+12]) (start u (2*k-3)) ∧
    2^(k+3)*start u (2*k-3)<n := by
  have hi := g.hi
  have left := (g.link odd (by rw [twelve];decide : 5∈choices 12) (s:=2*k-2) (by omega)).1
  have right := (g.link odd (by rw [twelve];decide : 6∈choices 12) (s:=2*k-3) (by omega)).1
  rw [show 2*k-2+(2*k+3)+12=4*k+13 by omega] at left
  rw [show 2*k-3+(2*k+3)+12=4*k+12 by omega] at right
  exact ⟨left,right,by rw [show k+3=k+6-3 by omega];exact g.saving (by omega) (by omega)⟩

private theorem indiv (rem : u%8=5) : ¬u∣3*(2^12-5) := by
  intro div
  obtain ⟨z,eq⟩ := div
  have prod : u*z=12273 := eq.symm
  have alt : u∣12273 := ⟨z,prod.symm⟩
  have guard : ∀ a∈List.range 112, a∣12273 → a%8≠5 := by decide +kernel
  by_cases small : u<112
  · exact guard u (List.mem_range.mpr small) alt rem
  have hi : z<112 := by
    by_contra! high
    have := Nat.mul_le_mul (by omega : 112≤u) high
    omega
  have other : z%8=5 := by
    have m : u*z%8=1 := by rw [prod]
    rw [Nat.mul_mod,rem] at m
    omega
  exact guard _ (List.mem_range.mpr hi) ⟨u,by rw [Nat.mul_comm,prod]⟩ other

theorem Site.ready12 (g : Site n k u 12 q) (odd : q%2=1) (hi : 5≤k) :
    Ready n k u 12 q := by
  have rem := g.phase.2.2
  refine ⟨g,odd,?_,indiv rem⟩
  by_cases tall : 7≤k
  · exact lt_of_lt_of_le (by decide : 4*4^12<3^16*5)
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by omega))
  have phase := (twelve_iff g.hi).mp ((open_iff g.hi g.src g.depth).mpr ⟨_,g,odd⟩)
  clear * - phase hi tall
  have ub : k≤6 := by omega
  interval_cases k <;> norm_num at phase ⊢ <;> omega

theorem at_twelve (hi : 5≤k) (src : n+5=2^(3*k)*u)
    (phase : 3^(2*k-1)*u%8192=4703) (s : ℕ) :
    ¬Seen (start u s) n 0 (5*k+14) ∧
    (Seen (start u s) n 0 (5*k+15) ↔ s=2*k-2 ∨ s=2*k-3) := by
  have h : 2≤k := by omega
  obtain ⟨q,g,odd⟩ := (open_iff h src (by decide : 7≤12)).mp ((twelve_iff h).mpr phase)
  have ready := g.ready12 odd hi
  refine ⟨ready.first s,?_⟩
  rw [show 5*k+15=5*k+12+3 by omega,ready.all,twelve]
  simp;omega

namespace Home

theorem old_address (hi : 4≤k) (hit : test k 12 t) :
    Refined.Candidate (root t) ∧ ∃ m<root t, m%12=5 ∧ Meet (root t) m := by
  by_cases large : 5≤k
  · exact family (by omega : 2≤k) (by decide) hit
      (by rw [twelve];decide : 5∈choices 12) (by rw [twelve];decide) (by omega) (by omega)
  have eq : k=4 := by omega
  subst k
  obtain ⟨u,q,g,odd⟩ := (test_iff (by decide : 2≤4) (by decide : 7≤12)).mp hit
  have low : start u 5%3=1 := by
    have src := g.src
    rw [exit] at src
    unfold start;norm_num at src ⊢;omega
  obtain ⟨lt,shape,join⟩ := checkpoint g odd (by rw [twelve];decide : 6∈choices 12)
    (s:=5) rfl le_rfl (by decide) low
  exact ⟨candidate t,_,lt,shape,_,_,join⟩

theorem first_row (t : ℕ) : test 4 12 t ↔ t%16777216=1339236 := by
  exact same (k:=4) (H:=12) (r:=1339236) (by unfold test;decide +kernel)

end Home
end CollatzMarks.Climbs
