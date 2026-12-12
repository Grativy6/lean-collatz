import CollatzMarks

/-! The deadline test asks for a common state at two independently
chosen ordinary times. -/
namespace IntervalClient
open CollatzMarks CollatzMarks.IntervalMap CollatzMarks.IntervalMap.Trial
open CollatzMarks.PairMap (Box)

theorem three_prices (h : ℕ) :
    ((∃ A B, B<A ∧ Transfer (row 27) (row 27) A B h) ↔ 112≤h) ∧
      (Slide h ↔ 24≤h) ∧ (Earlier h ↔ 18≤h) :=
  ⟨anchored h,slide_iff h,earliest h⟩

theorem multiples (m : ℕ) (p : 0<m) :
    (∀ t, Sample (row 27) (row 10) 3 2 18 (m*t)) ↔ 4096∣m :=
  stride le_rfl (by decide) p

theorem first (n : ℕ) : First n ↔ ∃ k, Minimum k ∧ n=2*k := first_minimum

theorem two_clocks (h : ℕ) :
    (Box 54 55 h ↔ 7≤h) ∧ (Box 270 271 h ↔ 9≤h) := by
  have a : Turn 27 2 := ⟨7,rfl,rfl,by decide +kernel⟩
  have b : Turn 135 3 := ⟨17,rfl,rfl,by decide +kernel⟩
  exact ⟨a.clocks le_rfl h,b.clocks (by decide) h⟩

theorem actual : (collatzStep^[7]) 54=94 ∧ (collatzStep^[7]) 55=94 ∧
    (collatzStep^[9]) 270=688 ∧ (collatzStep^[9]) 271=688 := by decide +kernel

theorem gap : CollatzTarget ↔ ∀ n>8957952, Allowed 13 6 9 n → Good n :=
  IntervalMap.remaining 13 6 9

#print axioms three_prices
#print axioms multiples
#print axioms first
#print axioms two_clocks
#print axioms actual
#print axioms gap
end IntervalClient
