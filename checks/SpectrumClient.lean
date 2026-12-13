import CollatzMarks.Mixed.Partners

namespace SpectrumClient
open CollatzMarks CollatzMarks.Spectrum

theorem lower_meeting {u : ℕ} (odd : u%2=1) (m : ℕ) (big : 4≤m) :
    ∃ r, m≤r ∧ r<m+102 ∧ exitValue u r%4=2 ∧ Mixed.Lower (start u r) := by
  obtain ⟨r,lo,hi,hard,h,_,pos,small,hit⟩ := window odd m big
  exact ⟨r,lo,hi,hard,_,pos,small,_,_,hit⟩

theorem both_needed :
    ¬ Limited 13 4 102 ∧ ¬ Limited 14 2 102 ∧ Limited 14 3 102 := by
  rw [schedule (by decide : 13≤14),schedule (by decide : 14≤14),
    schedule (by decide : 14≤14)]
  decide

set_option maxRecDepth 8000 in
theorem paid :
    let n := start 8402501 137
    exitValue 8402501 137%4=2 ∧ 0<n/8 ∧ n/8<n ∧
    (shortcut^[151]) n=(shortcut^[148]) (n/8) ∧
    (collatzStep^[292]) n=(collatzStep^[289]) (n/8) := by decide +kernel

/- A miss by one gate does not forbid a longer shortcut path. -/
set_option maxRecDepth 8000 in
theorem different_clocks :
    let n := start 3781 63
    exitValue 3781 63%4=2 ∧ gate (3^59*3781)=false ∧
    (shortcut^[77]) n ≠ (shortcut^[75]) (n/4) ∧
    (shortcut^[80]) n = (shortcut^[78]) (n/4) ∧
    (collatzStep^[152]) n=(collatzStep^[150]) (n/4) := by decide +kernel

#print axioms lower_meeting
#print axioms both_needed
#print axioms paid
#print axioms different_clocks
#print axioms all_divisions
#print axioms witness_boundaries
#print axioms schedule
end SpectrumClient
