import CollatzMarks.Across.Three

/-! The exact class count and two distinct quantifier orders,
read without a search cap on the visitor clock. -/
namespace DirectSpectrum
open CollatzMarks Across LocalFloor

theorem census :
    Across.grid.card=32127030 ∧ Across.removed.card=786567 ∧
    Across.remaining.card=31340463 ∧ touched.card=21659 :=
  ⟨grid_count,direct_count,remaining_count,label_count.1⟩

theorem exact (n : ℕ) :
    label n ∈ Across.remaining ↔ key n ∈ live ∧
      ¬∃ p<n, p%12=5 ∧ ∃ j, (collatzStep^[j]) p=n ∧ Reverse.oddMoves p j ≤ 12 :=
  Across.keep n

theorem at_137 : key 137 ∈ live ∧ height 137=591 :=
  ⟨(LocalFloor.read _).mpr (by unfold Refined.Candidate; decide +kernel),numbers.1⟩

theorem two_witnesses :
    (collatzStep^[18]) 125=137 ∧ Reverse.oddMoves 125 18=7 ∧
    (collatzStep^[19]) 41=137 ∧ Reverse.oddMoves 41 19=8 := by decide +kernel

theorem arbitrary (L B : ℕ) :
    (∃ x > B, Asks 137 L x 12 31) ∧ (∃ y > B, Asks 137 L y 13 33) ∧
    (∃ z > B, Asks 137 L z 14 35) :=
  triple (by decide) (by decide) L B

theorem cost (n : ℕ) (mark : n%12=5) (lo : n%531441=61373) :
    Direct n 12 ↔ n%1594323=1124255 := last_trit mark lo

theorem at_59 (n : ℕ) (mark : n%12=5) (col : n%2187=59) :
    Direct n 12 ↔ n%1594323=487760 := by
  rw [column59 mark col le_rfl]; simp

theorem closed_grid : CollatzTarget ↔
    ∀ a < 4478976, key a ∈ live → ∀ t, ∃ d, ¬Across.stays a d t := coverage

theorem open_grid (a : ℕ) (lo : a<4478976) (liveA : key a ∈ live) (d : ℕ) :
    ∃ t < 729*2^d, Across.stays a d t := any_depth lo liveA d

#print axioms DirectSpectrum.census
#print axioms DirectSpectrum.exact
#print axioms DirectSpectrum.arbitrary
#print axioms DirectSpectrum.at_59
#print axioms DirectSpectrum.closed_grid
#print axioms DirectSpectrum.open_grid
end DirectSpectrum
