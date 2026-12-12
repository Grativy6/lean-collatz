import CollatzMarks.Mixed.Barrier

/-! The arithmetic check for the odd-width obstruction. Separate
the blocks so Lean can release the reduction state between proofs. -/
namespace CollatzMarks.JumpBarrier

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
theorem checked (i : Fin 60) : cover 10 (1024*i.val)=true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem no_shortcut {x : ℕ} (lt : x<244735) (j : ℕ) :
    (shortcut^[j]) x≠496150 := from_blocks checked lt j

/-- Keeping the intermediate odd step changes this very question. -/
theorem ordinary_predecessor :
    165383<244735 ∧ collatzStep 165383=496150 := by decide +kernel

end CollatzMarks.JumpBarrier
