import CollatzMarks.Side.Trace

/-! Each block is a separate kernel reduction. -/
namespace CollatzMarks.Side

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
set_option Elab.async false in
theorem checked (b : Fin 22) : block b.val=true := by
  fin_cases b <;> as_aux_lemma => decide +kernel

theorem trace {p : ℕ} (low : p≤13181) (rem : p%12=5) (j : ℕ) :
    clear p j ((shortcut^[j]) p) := close checked low rem j

end CollatzMarks.Side
