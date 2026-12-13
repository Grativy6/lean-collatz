import CollatzMarks.FiveExit.Exclude

/-! The proposed partner eventually meets the other step-41
start. A different visitor gets there a hundred ticks earlier. -/
namespace CollatzMarks.FiveExit
open Beyond Entrance Reverse

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem block70 : exclude 35122735 78 182693744 33=true := by decide +kernel

set_option maxRecDepth 5000 in
theorem first71 {d : ℕ} (price : d≤5) (j : ℕ) :
    Clear 35122735 d j ↔ j<71 := by
  have earlier : Clear 35122735 d 70 := by
    rw [clear_iff,show (collatzStep^[70]) 35122735=182693744 by decide +kernel,
      show oddMoves 35122735 70=28 by decide +kernel]
    rintro ⟨p,pos,lt,t,hit,fee⟩
    exact excludes block70 ⟨p,pos,lt,t,hit,by omega⟩
  constructor
  · intro no
    by_contra! big
    apply no 30448957 (by decide) (by decide)
    exact ⟨71,big,1,by decide +kernel,
      by rw [show oddMoves 35122735 71=28 by decide +kernel,
        show oddMoves 30448957 1=1 by decide];omega⟩
  intro small
  exact earlier.earlier (by omega)

private def avoids (start : ℕ) : ℕ → Bool
  | 0 => false
  | t+1 => start != 32 && (start == 1 || avoids (collatzStep start) t)

private theorem skip {p f : ℕ} (ok : avoids p f=true) (j : ℕ) :
    (collatzStep^[j]) p≠32 := by
  induction f generalizing p j with
  | zero => contradiction
  | succ f ih =>
    rw [avoids,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,beq_iff_eq] at ok
    obtain ⟨now,rfl|next⟩ := ok
    · exact loop_avoids (by decide) j
    cases j with
    | zero => exact now
    | succ j => rw [Function.iterate_succ_apply];exact ih next j

set_option maxRecDepth 5000 in
theorem partner171 :
    partner 35122735=23734615 ∧
    (collatzStep^[171]) 35122735=16 ∧
    (collatzStep^[62]) 23734615=16 ∧
    ∀ i < 171, ∀ j, (collatzStep^[i]) 35122735≠(collatzStep^[j]) 23734615 := by
  refine ⟨by decide,by decide +kernel,by decide +kernel,?_⟩
  intro i le j hit
  obtain ⟨v,eq⟩ := Nat.exists_eq_add_of_le (by omega : i≤170)
  apply skip (by decide +kernel : avoids 23734615 67=true) (j+v)
  rw [Nat.add_comm,Function.iterate_add_apply,←hit,←Function.iterate_add_apply,
    Nat.add_comm v,←eq]
  decide +kernel

end CollatzMarks.FiveExit
