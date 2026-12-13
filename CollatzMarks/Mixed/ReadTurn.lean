import CollatzMarks.Mixed.Substitute

/-! The old trit tests are exact for a longer window once the
clock compression is known. The floor is needed for necessity. -/
namespace CollatzMarks.Entrance
open Incoming PairArrival IntervalMap ExitBudget Reverse
variable {k d r h b : ℕ}

def flags (d h k : ℕ) := found d h (k%3^d) || partner d h (k%3^d)

theorem phase (turn : Turn k r) (long : 2≤r) : k%4=3 := by
  obtain ⟨u,eq,_,_⟩ := turn
  have : 4∣k+1 := (pow_dvd_pow 2 long).trans ⟨u,eq⟩
  omega

theorem quick_flags (odd : k%2=1) (large : 2^(d+4)*3^d≤k) (fuel : 3^d<2^h) :
    Quick k d ↔ flags d h k=true := by
  rw [quick_iff odd,flags,Bool.or_eq_true,exact_test odd large fuel,partner_iff large fuel]

theorem classify (turn : Turn k r) (long : 2≤r) (cap : d≤10)
    (large : 2^(d+4)*3^d≤k) (fuel : 3^d<2^h) :
    Has k r d ↔ flags d h k=true := by
  have height : 7≤k := by
    have p := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤d+4 by omega)
    have a := p.trans (Nat.le_mul_of_pos_right _ (by positivity : 0<3^d))
    omega
  have := phase turn long
  exact (substitute turn long height cap).trans (quick_flags (by omega) large fuel)

theorem Has.more (ok : Has k r d) (le : d≤b) : Has k r b := by
  obtain ⟨p,pos,small,i,within,j,eq,bill⟩ := ok
  exact ⟨p,pos,small,i,within,j,eq,by omega⟩

theorem Has.lower (ok : Has k r d) : ∃ p>0, p<k ∧ Meet k p := by
  obtain ⟨p,pos,small,i,_,j,eq,_⟩ := ok
  exact ⟨p,pos,small,i,j,eq.symm⟩

theorem Has.excludes (ok : Has k r d) : ¬Minimum k := by
  obtain ⟨_,pos,low,hit⟩ := ok.lower
  exact fun h => low.not_ge (h.floor pos hit)

end CollatzMarks.Entrance
