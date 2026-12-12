import CollatzMarks

/-! Small receiver-side controls. These are observations about the
left price relative to an already screened starting number. -/
open CollatzMarks

theorem choices :
    Receiver.answer 47634175167728743=true ∧
    Receiver.answer 9902532395035=false ∧
    Receiver.answer 36238413905947=true ∧
    Receiver.answer 57661217265691=false := by
  decide +kernel

theorem withheld :
    47634175167728743 ≡ 9902532395035 [MOD 4*3^22] ∧
    36238413905947 ≡ 57661217265691 [MOD 2^11*3^21] := by
  decide +kernel

example (d : ℕ) :
    Receiver.Determines d 3 22 ∧
    (∀ t, ¬Receiver.Determines d 2 t) ∧ (∀ b, ¬Receiver.Determines d b 21) := by
  simp [Receiver.exact_digits]

example (d B : ℕ) : ∃ q, Cluster.retained d q ∧
    B ≤ Exit.start q ∧ ReachesOne (Exit.start q) ∧
    Receiver.read q 0 1=Exit.start q ∧ Receiver.read q 0 2<Exit.start q := by
  obtain ⟨t,big,good,ok,_,less,_⟩ := TwoEarlier.every_depth d B
  have e : Exit.start (TwoEarlier.exitQ t)=TwoEarlier.start t := by
    simp [Exit.start,Origin.unique (TwoEarlier.source t)]
  refine ⟨_,ok,by rwa [e],by rwa [e],Receiver.unchanged (Cluster.both ok).2.1.1,?_⟩
  rwa [e]

#print axioms choices
#print axioms withheld
#print axioms Receiver.remaining
#print axioms Receiver.exact_digits
#print axioms Receiver.joint_injective

example : True := by
  fail_if_success have : CollatzTarget := Receiver.remaining (fun _ => 131)
  trivial
