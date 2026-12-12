import CollatzMarks.PairArrival.Change
import CollatzMarks.PairArrival.Survivor

/-! Test the exported statements from a separate client. -/
namespace ArrivalClient
open CollatzMarks CollatzMarks.PairArrival

theorem forty : (collatzStep^[9]) 14=40 ∧ (collatzStep^[9]) 15=40 ∧
    (collatzStep^[11]) 14=10 ∧ (collatzStep^[12]) 15=5 := by decide +kernel

theorem immediate :
    Offer 4103 8206 1 0 (fun p => 0<p) ∧
    ¬ Offer 4103 8207 1 8 (fun p => 0<p) ∧
    Offer 4103 8207 1 9 (fun p => 0<p) := by
  exact ⟨(one_move 2 false 0).mpr (by decide),
    fun x => (show ¬time 2 true≤8 by decide) ((one_move 2 true 8).mp x),
    (one_move 2 true 9).mpr (by decide)⟩

theorem unchanged (H : ℕ) :
    Offer 4103 8206 1 H (fun p => p%12=5) ↔ 12≤H :=
  marked_stable (side 2 false)

theorem higher (H : ℕ) :
    Offer 5574663 11149326 7 H (fun p => 0<p) ↔ 11≤H :=
  first_any (side 2722 false) (by decide +kernel)

theorem persistent (b d h : ℕ) : (PairArrival.cells b d h).Nonempty :=
  PairArrival.nonempty b d h

#print axioms immediate
#print axioms unchanged
#print axioms higher
#print axioms persistent
end ArrivalClient
