import CollatzMarks.Mixed.Checked
import CollatzMarks.PairArrival.Joining

/-! A whole binary progression admits descent by meeting a smaller start,
though no fixed forward horizon and odd-move allowance suffice on that
same progression. The delayed examples can be chosen in any component. -/
namespace CollatzMarks.Mixed
open AfterTurn ExitBudget Reverse Incoming PairArrival IntervalMap
open private profile_shift from CollatzMarks.Window

def source (q : ℕ) := 32768*q+26367
def entry (q : ℕ) := 59049*q+47516

variable {q r d : ℕ}

theorem initial (q : ℕ) :
    (collatzStep^[25]) (source q) = entry q ∧ oddMoves (source q) 25=10 := by
  have eq : shortcutProfile 15 26367=(10,47516) := by decide +kernel
  have hit := ordinary_profile 15 q 26367
  rw [eq] at hit
  have cost := (profile_bill 15 (source q)).1
  have exacts : Thin.odds 15 (source q)=10 := by
    unfold Thin.odds source
    rw [show (32768:ℕ)=2^15 from rfl,profile_shift,eq]
  rw [exacts] at cost
  change (collatzStep^[25]) (32768*q+26367)=59049*q+47516 at hit
  exact ⟨hit,cost⟩

theorem wait (rise : 2^r∣entry q+1) (pos : 0<r) (digits : 3^d∣q) :
    Protected (source q) (source q) (25+2*r) d := by
  apply Guard.earlier
  rw [oddMoves_add,(initial q).1,(initial q).2,rise_count rise,
    Nat.add_comm 25,Function.iterate_add_apply,(initial q).1]
  intro p j hit fee
  change (collatzStep^[j]) p=endValue (entry q) r at hit
  have rem : endValue (entry q) r%3≠1 := by
    obtain ⟨u,eq⟩ := rise
    have val := end_eq eq
    have := dvd_mul_of_dvd_left (dvd_pow_self 3 pos.ne') u
    omega
  obtain ⟨s,len,trace⟩ := finish rem hit
  have bill := (profile_bill s p).1
  unfold Thin.odds at bill
  rw [len] at bill
  have div : 3^((shortcutProfile s p).1-r)∣59049*q := by
    refine (pow_dvd_pow 3 (show (shortcutProfile s p).1-r≤10+d by omega)).trans ?_
    rw [pow_add]
    exact Nat.mul_dvd_mul_left (3^10) digits
  exact sharp_band.shield (by decide) (by omega) rise div ((end_rise rise).trans trace.symm)

theorem arbitrarily_late {z : ℕ} (pos : 0<z) (H d floor : ℕ) :
    ∃ q>floor, Meet (source q) z ∧
      (∃ y>0, y<source q ∧ Meet (source q) y) ∧
      Protected (source q) (source q) H d := by
  obtain ⟨q,big,trits,bits,link⟩ :=
    AfterTurn.prescribe pos 26367 47516 15 10 (H+1) d 0 floor
  have run : 2^(H+1)∣entry q+1 := Nat.modEq_zero_iff_dvd.mp bits
  obtain ⟨y,live,low,_,go⟩ := binary_line q
  refine ⟨q,big,link,⟨y,live,low,go⟩,?_⟩
  intro i le
  exact wait run (by omega) trits i (by omega)

/-- A fixed rectangle on the two ordinary clocks fails even with all
positive candidates below the original start. -/
theorem no_deadline {z : ℕ} (pos : 0<z) (H J floor : ℕ) :
    ∃ q>floor, Meet (source q) z ∧ Clear (source q) H J ∧
      ∃ y>0, y<source q ∧ Meet (source q) y := by
  obtain ⟨q,large,link,yes,no⟩ := arbitrarily_late pos H J floor
  refine ⟨q,large,link,?_,yes⟩
  intro p small i li j lj hit
  have fee := Mirror.moves_le p j
  exact small.not_ge (no i li p j hit (by omega))

end CollatzMarks.Mixed
