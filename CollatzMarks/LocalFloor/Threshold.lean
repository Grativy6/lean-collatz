import CollatzMarks.LocalFloor.Tail

/-! Exactly where the residue-only calculation stops catching
the H = 12 checkpoint family. -/
namespace CollatzMarks.LocalFloor
open Thin Climbs
variable {k t d i u q : ℕ}

private theorem last_part (hi : 4≤k) (g : Site (Home.exit t) k u 12 q)
    (odd : q%2=1) (lo : 10+3*k≤11+i) (le : i≤3*k+12) :
    bar i (digit (11+i) (Home.root t)) ≤ odds (11+i) (Home.root t) ↔
    i<3*k+10 ∨ (i<3*k+11 ∧ 5≤k) ∨ 25≤k := by
  have h := tail (j:=i+1-3*k) hi g odd (by omega)
  rw [show 3*k+(i+1-3*k)-1=i by omega,show 10+3*k+(i+1-3*k)=11+i by omega] at h
  rw [h];omega

theorem through (hi : 4≤k) (hit : Home.test k 12 t) (le : d≤3*k+12) :
    passes d (Home.root t) ↔ d<3*k+10 ∨ (d<3*k+11 ∧ 5≤k) ∨ 25≤k := by
  obtain ⟨_,_,g,odd⟩ := (Home.test_iff (by omega : 2≤k) (by decide : 7≤12)).mp hit
  constructor
  · intro ok
    by_cases lo : 10+3*k≤11+d
    · exact (last_part hi g odd lo le).mp (ok _ le_rfl)
    omega
  intro yes j small
  rcases le_total (11+j) (10+3*k) with before|after
  · exact early g.src before
  exact (last_part hi g odd after (small.trans le)).mpr (by omega)

theorem threshold (hi : 4≤k) (hit : Home.test k 12 t) :
    passes (3*k+12) (Home.root t) ↔ 25≤k := by
  rw [through hi hit le_rfl];omega

theorem first_short (hi : 4≤k) (small : k<25) (hit : Home.test k 12 t) :
    let j := if k=4 then 3*k+10 else 3*k+11
    passes (j-1) (Home.root t) ∧ ¬passes j (Home.root t) := by
  dsimp
  split <;> rw [through hi hit (by omega),through hi hit (by omega)] <;> omega

theorem endpoint (hi : 4≤k) (hit : Home.test k 12 t) :
    odds (11+(3*k+12)) (Home.root t)=12+2*k ∧ digit (11+(3*k+12)) (Home.root t)=20 := by
  obtain ⟨_,_,g,odd⟩ := (Home.test_iff (by omega : 2≤k) (by decide : 7≤12)).mp hit
  obtain ⟨cost,rem⟩ := representative (terminal g odd) (le_refl 13)
  rw [show 11+(3*k+12)=10+3*k+13 by omega,score_add,(block_at g.src).1,cost,
    show odds 13 63256=3 by decide +kernel]
  refine ⟨by omega,?_⟩
  rw [digit,Nat.add_comm (10+3*k),Function.iterate_add_apply]
  exact rem.trans (by decide +kernel)

theorem passes_yet_met (hi : 25≤k) (hit : Home.test k 12 t) :
    key (Home.root t)∈live ∧ passes (3*k+12) (Home.root t) ∧ Return (Home.root t) := by
  have h : 4≤k := by omega
  have eq : key (Home.root t)=key 236201 := fixed _ _
  rw [eq]
  exact ⟨old_home,(threshold h hit).mpr hi,(Home.old_address h hit).2⟩

end CollatzMarks.LocalFloor
