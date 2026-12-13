import CollatzMarks.SievePath.Grid

/-! The same 352-bit refinement as the single-horizon census.
All 353 prefix scores from shortcut 11 to shortcut 363 count. -/
namespace CollatzMarks.SievePath
open Thin
open private starting_score from CollatzMarks.Thin

def total352 : ℕ :=
  111395287706903076764410211990661102010716169997206483694820507473608372042501531740627484602558444061788

private def sums : List ℕ := [
  0,
  0,
  0,
  0,
  0,
  95007270230044472055833856684795770213800655151998575023196880303515656766456530506021263631889576,
  474907765696260059671211372285385830377483524385739090553047996464022395320791384029624184845581758,
  1347372374907611740454204123189460887401349426271756950232439789783787863530897446406673581689757352,
  3114261333372089148879098711521964820046173693787912850875941928057314850228338772883793253946951650,
  6542408142975355136224438971871938475698299406921051922035339420473430728994607471767214310820707162,
  12917088916459520185014958895963897523677715787569128502422696270458495891052893536062911782620199620]

private def column (i : ℕ) := sums[i]?.getD 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
private theorem checked : ∀ i : Fin 11, width 352 i.val=column i.val := by
  intro i
  fin_cases i <;> as_aux_lemma => decide +kernel

private def cached :=
  (rows.map fun i => weight i*column (odds 11 i)).sum

private theorem ready : cells 352=cached := by
  rw [fast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i ok
  have h := of_decide_eq_true (List.mem_filter.mp ok).2
  exact congrArg (fun x => weight i*x) (checked ⟨_,Nat.lt_succ_of_le (starting_score i h)⟩)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem census : cells 352=total352 := by
  rw [ready]
  decide +kernel

theorem share :
    1214250*2^352 < 100000000*cells 352 ∧
    100000000*cells 352 < 1214251*2^352 := by
  rw [census]
  decide +kernel

end CollatzMarks.SievePath
