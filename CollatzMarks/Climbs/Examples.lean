import CollatzMarks.Climbs.Twelve

/-! A few sharply different outcomes. The long example verifies
each length rather than assuming that the list forms an interval. -/
namespace CollatzMarks.Climbs
open Entrance

theorem sixteen : choices 16=[7,8] := by decide +kernel
theorem thirty_four : choices 34=[13,14,15,16] := by decide +kernel
theorem ninety_four : choices 94=[29,30,43,44] := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem eight_lengths : choices 208=[97,98,103,104,109,110,111,112] := by decide +kernel

theorem blanks : ∀ H∈[7,8,9,10,11,13,14,15,17], choices H=[] := by decide +kernel

/-- The old exponent is 2k−1, and no eligible clock on that
start reaches this first new opportunity. -/
theorem old_misses {k n u : ℕ} (hi : 5≤k) (src : n+5=2^(3*k)*u)
    (phase : 3^(2*k-1)*u%8192=4703) :
    ¬Seen (MinusFive.Bridge.guest k u) n 0 (5*k+15) := by
  exact (at_twelve hi src phase (2*k-1)).2.not.mpr (by omega)

theorem scattered {n u q : ℕ} (g : Ready n 137 u 208 q) (s : ℕ) :
    ¬Seen (start u s) n 0 895 ∧
      (Seen (start u s) n 0 896 ↔ s∈[165,166,167,168,173,174,179,180]) := by
  refine ⟨g.first _,?_⟩
  rw [show 896=5*137+208+3 by decide,g.all,eight_lengths]
  simp
  omega

namespace Home

theorem witness (j : ℕ) :
    let t := 1339236+16777216*j
    let n := root t
    let m := 3603107544701+45137758519296*j
    Refined.Candidate n ∧ m<n ∧ m%12=5 ∧ (collatzStep^[54]) n=(collatzStep^[30]) m := by
  let t := 1339236+16777216*j
  have hit := (first_row t).mpr (by unfold t;omega)
  obtain ⟨u,q,g,odd⟩ := (test_iff (by decide : 2≤4) (by decide : 7≤12)).mp hit
  have src := g.src
  rw [exit] at src
  have eq : u=28149277693+352638738432*j := by unfold t at src;omega
  have low : start u 5%3=1 := by unfold start;omega
  obtain ⟨lt,shape,join⟩ := checkpoint g odd (by rw [twelve];decide : 6∈choices 12)
    (s:=5) rfl le_rfl (by decide) low
  have num : 4*start u 5+1=3603107544701+45137758519296*j := by unfold start;omega
  rw [num] at lt shape join
  exact ⟨candidate _,lt,shape,join⟩

end Home
end CollatzMarks.Climbs
