import CollatzMarks.First158.Four

/-! Nine possible lengths, with the same bound on the starting
offset for each one. The final trit test discards multiples of
three and the split at an odd step discards even offsets. -/
namespace CollatzMarks.First158
open Thin
variable {a v j c y x : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
set_option Elab.async false in
private theorem grid (i : Fin 9) :
    ∀ p∈List.range 513, screen p (157+i.val)=true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem four_cases (state : mirror v a=(158-j,c)) (hit : 3^j*(x+c)=2^80*y+1)
    (price : odds 80 x=j) (live : 2≤c) (small : c<2^80) (cap : j≤80)
    (lo : 157≤v) (hi : v≤165) (low : a≤512) (odd : a%2=1)
    (unit : a%3≠0) : chosen a v := by
  have e := low_bits hit small
  have h := grid ⟨v-157,by omega⟩ a (List.mem_range.mpr (by omega))
  change screen a (157+(v-157))=true at h
  rw [Nat.add_sub_of_le lo,screen,state] at h
  dsimp only at h
  rw [show 158-(158-j)=j by omega,e,price] at h
  rcases of_decide_eq_true h with bad|bad|bad|bad|ok
  · exact False.elim ((by omega : a%2≠0) bad)
  · exact False.elim (unit bad)
  · exact False.elim ((by omega : ¬c≤1) bad)
  · exact False.elim (bad rfl)
  exact ok

end CollatzMarks.First158
