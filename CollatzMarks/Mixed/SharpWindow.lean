import CollatzMarks.Mixed.Detector

/-! The exact worst window changes on the fourteenth extra shortcut.
The lower bound tests every positive division and both independent clocks. -/
namespace CollatzMarks.Spectrum

theorem Covers.extend {t w t' w' : ℕ} (old : Covers t w) (time : t≤t') (size : w≤w') :
    Covers t' w' := by
  intro u odd m big
  obtain ⟨r,lo,hi,side,h,pos,i,hi',j,hj,hit⟩ := old u odd m big
  exact ⟨r,lo,by omega,side,h,pos,i,by omega,j,by omega,hit⟩

private def absent (t l : ℕ) : Bool :=
  (List.range l).all fun j => !(detects 8402501 t (36+j))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem table :
    absent 13 127=true ∧ absent 14 101=true ∧
      detects 8402501 13 163=true ∧ detects 8402501 14 137=true := by
  decide +kernel

private theorem gap {t l : ℕ} (large : 3^t≤8402501) (empty : absent t l=true) :
    ∀ r, 36≤r → r<36+l → ¬ Slot 8402501 t r := by
  intro r lo hi slot
  have tall : 3^t<2^r := lt_of_le_of_lt large
    (lt_of_lt_of_le (by decide : 8402501<2^36) (Nat.pow_le_pow_right (by decide) lo))
  have yes := (complete large tall).mp slot
  unfold absent at empty
  have no := List.all_eq_true.mp empty (r-36) (List.mem_range.mpr (by omega))
  simp [show 36+(r-36)=r by omega,yes] at no

theorem exact_thirteen {t : ℕ} (lo : 9≤t) (hi : t≤13) (w : ℕ) :
    Covers t w ↔ 128≤w := by
  constructor
  · intro c
    by_contra! few
    obtain ⟨r,a,b,s⟩ := (c.extend hi (le_refl w)) 8402501 (by decide) 36 (by decide)
    exact gap (by decide) table.1 r a (by omega) s
  · exact nine.extend lo

theorem exact_fourteen (w : ℕ) : Covers 14 w ↔ 102≤w := by
  constructor
  · intro c
    by_contra! few
    obtain ⟨r,a,b,s⟩ := c 8402501 (by decide) 36 (by decide)
    exact gap (by decide) table.2.1 r a (by omega) s
  · exact fourteen.extend le_rfl

theorem witness_boundaries :
    (∀ r, 36≤r → r<163 → ¬Slot 8402501 13 r) ∧ Slot 8402501 13 163 ∧
    (∀ r, 36≤r → r<137 → ¬Slot 8402501 14 r) ∧ Slot 8402501 14 137 := by
  exact ⟨gap (by decide) table.1,(complete (by decide) (by decide)).mpr table.2.2.1,
    gap (by decide) table.2.1,(complete (by decide) (by decide)).mpr table.2.2.2⟩

end CollatzMarks.Spectrum
