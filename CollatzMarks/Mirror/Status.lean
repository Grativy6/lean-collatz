import CollatzMarks.Mirror.Replacement

/-! Exact answers for three partner requirements on the same input.
The unit answer can exclude a least failing unit even before a
checkpoint is available. -/
namespace CollatzMarks.Mirror.Seventeen
open Reverse

def UnitBy (j k : ℕ) :=
  ∃ p b, p<source j ∧ p%3≠0 ∧ fresh (source j) p 33 b ∧ oddMoves p b≤k

theorem any_by (j k : ℕ) : AtMost false 17 (source j) k ↔ 48≤k := by
  refine ⟨fun ok => (one_trit_prices k).1.mp (ok.retain (by simp)),?_⟩
  exact fun enough => AtMost.mono (family.mpr ⟨j,rfl⟩) enough

theorem units_by (j k : ℕ) (cap : k≤52) :
    UnitBy j k ↔ (48≤k ∧ j%3≠0) ∨ (52≤k ∧ (j%243=42 ∨ j%243=123)) := by
  constructor
  · rintro ⟨p,b,small,unit,first,price⟩
    by_cases gap : j%3=0
    · have hit : UnitRoute j p b := ⟨small,unit,first,price.trans cap⟩
      have paid := (forced52 gap hit).2.1
      exact .inr ⟨by omega,(unit_classes gap).mp ⟨p,b,hit⟩⟩
    have run : 2^17∣source j+1 := ⟨quotient j,by rw [given,pow_zero,mul_one]⟩
    exact .inl ⟨(any_by j k).mp ⟨by decide,run,p,b,small,by simp,first,price⟩,gap⟩
  rintro (⟨enough,normal⟩|⟨enough,code⟩)
  · obtain ⟨p,unit,small,_,first,price⟩ := (unit_iff j).mpr normal
    exact ⟨p,_,small,unit,first,price.le.trans enough⟩
  obtain ⟨p,b,small,unit,first,price⟩ := (unit_classes (j:=j) (by omega)).mpr code
  exact ⟨p,b,small,unit,first,price.trans enough⟩

theorem marked_gap {j : ℕ} (gap : j%3=0) (k : ℕ) (cap : k≤53) :
    AtMost true 17 (source j) k ↔ 53≤k ∧ j%729=42 := by
  constructor
  · intro ok
    have code := (checkpoint53 gap).mp (ok.mono cap)
    refine ⟨?_,code⟩
    by_contra! early
    obtain ⟨_,_,p,b,small,mark,hit,paid⟩ := ok
    have residue := mark rfl
    have route : UnitRoute j p b := ⟨small,by omega,hit,by omega⟩
    have eq := (forced52 gap route).2.2
    clear * - eq residue
    omega
  exact fun ⟨enough,code⟩ => ((checkpoint53 gap).mpr code).mono enough

/-- Exactly 164 out of 243 index residues provide the smaller unit at
this observation within 52 odd operations. -/
theorem covered (j : ℕ) :
    UnitBy j 52 ↔ j%3≠0 ∨ j%243=42 ∨ j%243=123 := by
  rw [units_by j 52 le_rfl];simp

theorem covered_count :
    ((Finset.range 243).filter (fun j => j%3≠0 ∨ j%243=42 ∨ j%243=123)).card=164 := by
  decide +kernel

theorem least_filter {j : ℕ} (failure : LeastUnitFailure (source j)) :
    j%3=0 ∧ j%243≠42 ∧ j%243≠123 := by
  have no : ¬UnitBy j 52 := by
    rintro ⟨p,b,small,unit,first,_⟩
    exact failure.no_meeting small unit ⟨_,_,first.1⟩
  rw [covered] at no
  push Not at no
  exact no

end CollatzMarks.Mirror.Seventeen
