import CollatzMarks

/-! Consumer examples. One raw destination, two possible initial
parameters. On a second pair the original static test selects just one. -/
namespace CollatzMarks.SwapClient
open Roll

theorem small : senders 24 1 = {(116,10),(51,14)} ∧
    (screened 24 1).card=0 := by decide +kernel

theorem two_inputs : senders 7260864 1 = {(34421876,10),(15298611,14)} ∧
    screened 7260864 1 = {(15298611,14)} := by decide +kernel

theorem active : Front.retained 10 15298611 := by
  refine ⟨⟨by decide +kernel,?_⟩,?_,?_,?_⟩
  · rw [TernaryPrice.extra,TernaryPrice.at4,TernaryPrice.at6,TernaryPrice.at7]
    decide +kernel
  · unfold Rewind.unresolved;decide +kernel
  · unfold Front.test Front.stays;decide +kernel
  · rw [LateSwap.scheduled_iff];decide +kernel

/-- This surviving one-trade ticket has an outside terminal parameter.
The extra offset gives a meeting twelve steps after the trade. -/
theorem terminal :
    Front.Ticket (fun _ => 10) 1 7260864 ∧ First 7260864 12 ∧
    atLeft 7260864 12=6892150 ∧ First 34421876 22 ∧ First 15298611 26 ∧
    (collatzStep^[271]) 6367231=1 := by
  have edges := twins 29880
  obtain ⟨out,same,point⟩ := Crossing.twelve 14181
  have path : Chain 15298611 1 14 7260864 := Chain.cons edges.2 (.stay _)
  refine ⟨⟨out,fun _ => Front.end_lane path active.1.1.1,_,_,active,path⟩,same,point,
    edges.1.swap.first same,edges.2.swap.first same,by decide +kernel⟩

/-- The disputed cost-thirteen case has an exact two-step parent,
even though it is above the starting value. -/
theorem handoff :
    Origin.decode 27797316=some (7712767,10) ∧
    (collatzStep^[33]) 7712767=(collatzStep^[2]) 7817995 ∧
    7712767<7817995 ∧ 72*7817995≤73*7712767 ∧
    (shortcut^[5]) 7817995<7712767 := by decide +kernel

#print axioms small
#print axioms two_inputs
#print axioms active
#print axioms terminal
#print axioms handoff

end CollatzMarks.SwapClient
