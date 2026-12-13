import CollatzMarks.First158.Frontier

/-! Close the 72 remaining subtrees separately. Together with
the branch argument they cover every possible incoming path. -/
namespace CollatzMarks.First158

set_option maxRecDepth 12288 in
set_option maxHeartbeats 16000000 in
set_option Elab.async false in
private theorem groups (i : Fin 72) :
    testNode (cut.get ⟨i.val,by rw [cut_count];exact i.isLt⟩)=true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem verified : check 78 1 (4^78)=true := by
  apply combine (k:=14)
  intro v hv
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp (show v∈cut from hv)
  subst v
  exact groups ⟨i.val,by rw [←cut_count];exact i.isLt⟩

end CollatzMarks.First158
