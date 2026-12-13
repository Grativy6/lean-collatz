import CollatzMarks.First158.Guard

/-! One halving after the known meeting, use the 80-input
certificate. This time allow a factor of four more in the price. -/
namespace CollatzMarks.First158

def more := frontier 14 80 1 (4^81)
theorem pieces : more.length=85 := by decide +kernel

set_option maxRecDepth 12288 in
set_option maxHeartbeats 20000000 in
set_option Elab.async false in
private theorem parts (i : Fin 85) :
    testNode (more.get ⟨i.val,by rw [pieces];exact i.isLt⟩)=true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem limit : check 80 1 (4^81)=true := by
  apply combine (k:=14)
  intro v hv
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp (show v∈more from hv)
  subst v
  exact parts ⟨i.val,by rw [←pieces];exact i.isLt⟩

end CollatzMarks.First158
