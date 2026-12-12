import CollatzMarks.Mixed.Width

/-! Receiver for the extension and its exact cost. -/
namespace JumpClient
open CollatzMarks Mixed Uniform JumpFamily

theorem old_fails : Search.possible line=false := by
  exact Bool.eq_false_iff.mpr fun h =>
    no_old_word ((Search.correct (by decide : 0<line.a)).mp h)

theorem new_succeeds : Search.expanded line=true :=
  (Search.expanded_iff (by decide : 0<line.a)).mpr ⟨_,accepted⟩

theorem repaired (q : ℕ) : Lower (262144*q+244735) := lower q

theorem choice (m : ℕ) (positive : 0<m) :
    Covered m ↔ m%2=0 := exact_cost m positive

theorem no_odd_width (d : ℕ) : ¬Covered (3^d) := by
  have h := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=d))
  rw [choice _ (by positivity),h];decide

theorem no_artificial_win :
    Jump.accepts line line "J".toList=false ∧
    Jump.accepts line line "UUUUUUUUUUUUUUUUUUJ".toList=false ∧
    Jump.accepts line line "UUUUUUUUUUUUUUUUUUJEOOEOOOEOOOOE".toList=false := by
  decide +kernel

theorem on_grid (a : ℕ) (ok : ∃ w, Jump.accepts ⟨2^18*3^7,a⟩ ⟨2^18*3^7,a⟩ w=true) :
    ∃ v : List Char, v.length≤119 ∧ v.count 'T'+v.count 'J'≤1 ∧
        Jump.accepts ⟨2^18*3^7,a⟩ ⟨2^18*3^7,a⟩ v=true := by
  have found := (extended_bound (k:=⟨2^18*3^7,a⟩) (by norm_num)).mp ok
  simpa only [show cap (2^18*3^7)=119 by decide +kernel] using found

#print axioms old_fails
#print axioms new_succeeds
#print axioms repaired
#print axioms choice
#print axioms on_grid
end JumpClient
