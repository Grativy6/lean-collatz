import CollatzMarks.SievePath.Screen

/-! Standalone checks at the old address and on two delayed reads. -/
namespace ClimbClient
open CollatzMarks Climbs Entrance Reverse

theorem at23 :
    let n := 2911929232499494979895291
    (∀ s, ¬Seen (start 4933 s) n 0 129) ∧
    (∀ s, Seen (start 4933 s) n 0 130 ↔ s=43 ∨ s=44) ∧
    (∀ s t, Hit 4933 s ((collatzStep^[130]) n) 49 t ↔
      (s=43 ∧ t=104 ∨ s=44 ∧ t=105)) := by
  let n := 2911929232499494979895291
  have src : n+5=2^(3*23)*4933 := by decide +kernel
  have phase : 3^(2*23-1)*4933%8192=4703 := by decide +kernel
  have exacts := at_twelve (by decide : 5≤23) src phase
  obtain ⟨q,g,odd⟩ := (open_iff (by decide : 2≤23) src (by decide : 7≤12)).mp
    ((twelve_iff (by decide : 2≤23)).mpr phase)
  have ready := g.ready12 odd (by decide)
  refine ⟨fun s => (exacts s).1,fun s => (exacts s).2.trans or_comm,?_⟩
  intro s t
  change Hit 4933 s ((collatzStep^[5*23+12+3]) n) (2*23+3) t ↔ _
  rw [(g.next odd).1,ready.at_clock,Climbs.twelve]
  simp;omega

theorem handoff :
    let n := 14021108460026537
    let p := 2105541060018173
    Refined.Candidate n ∧ p<n ∧ p%12=5 ∧
      (collatzStep^[69]) n=4051773483960928 ∧
      (collatzStep^[43]) p=4051773483960928 ∧
      SievePath.alive 236201 33 SievePath.key ∧
      SievePath.key∉SievePath.screen 236201 33 := by
  refine ⟨Climbs.Home.candidate SievePath.key,by decide,by decide,by decide +kernel,
    by decide +kernel,by decide +kernel,?_⟩
  intro h
  rw [SievePath.screen,if_pos (by decide),SievePath.rest,Finset.mem_filter] at h
  exact h.2 (by decide)

theorem at137 (B : ℕ) :
    ∃ n>B, ∃ u, ∀ s, Seen (start u s) n 0 896 ↔ s∈[165,166,167,168,173,174,179,180] := by
  obtain ⟨n,high,_,_,u,q,g⟩ := sample (by decide : 2≤137) (by decide : 7≤208)
    (by decide : 0<1) 0 0 B
  exact ⟨_,high,u,fun s => (scattered g s).2⟩

#print axioms CollatzMarks.Climbs.missed
#print axioms CollatzMarks.Climbs.Home.old_address
#print axioms CollatzMarks.SievePath.checkpoint_iff
#print axioms CollatzMarks.SievePath.strict
#print axioms ClimbClient.at23
#print axioms ClimbClient.handoff
#print axioms ClimbClient.at137

end ClimbClient
