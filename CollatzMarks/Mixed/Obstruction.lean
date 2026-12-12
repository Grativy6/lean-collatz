import CollatzMarks.Mixed.Handoff

/-! The later handoff keeps the same finite-window obstruction.
This time the useful pivot took two ordinary steps to reach the shared value. -/
namespace CollatzMarks.Stitch
open Mixed AfterTurn ExitBudget PairArrival Reverse

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem corridor : Strict 19455 39443 262144 531441 := by
  refine BandCheck.sound (D:=105) (t:=27) (by decide) ?_ ?_ ?_
  all_goals decide +kernel

theorem delay {q r d : ℕ} (rise : 2^r∣middle q+1) (pos : 0<r) (trits : 3^d∣q) :
    Protected (source q) (source q) (30+2*r) d := by
  refine corridor.prefix (q:=q) (by decide) (by omega) (at_thirty q).1 (at_thirty q).2 rise pos ?_
  rw [pow_add]
  exact Nat.mul_dvd_mul_left (3^12) trits

theorem beyond {z : ℕ} (positive : 0<z) (H d floor : ℕ) :
    ∃ q>floor, Meet (source q) z ∧ Lower (source q) ∧
      Protected (source q) (source q) H d := by
  obtain ⟨q,high,digits,bits,link⟩ :=
    AfterTurn.prescribe positive 19455 39443 18 12 (H+1) d 0 floor
  have run : 2^(H+1)∣middle q+1 := Nat.modEq_zero_iff_dvd.mp bits
  refine ⟨q,high,link,lower q,?_⟩
  intro i le
  exact delay run (by omega) digits i (by omega)

theorem no_fixed_rectangle {z : ℕ} (positive : 0<z) (H J floor : ℕ) :
    ∃ q>floor, Meet (source q) z ∧ Lower (source q) ∧ Clear (source q) H J := by
  obtain ⟨q,high,link,yes,no⟩ := beyond positive H J floor
  refine ⟨q,high,link,yes,?_⟩
  intro p small i li j lj hit
  exact small.not_ge (no i li p j hit (by have := Mirror.moves_le p j;omega))

end CollatzMarks.Stitch
