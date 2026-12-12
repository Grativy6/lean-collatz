import CollatzMarks.AfterTurn.Drop

/-! The original pair has a known first meeting at nine. Neither that
deadline nor the two finite tests give a deadline for smaller partners. -/
namespace CollatzMarks.AfterTurn
open IntervalMap PairMap

def address : ℕ := 602562254

theorem location {v : ℕ} (bits : 2^13∣exitValue v+1) (trits : 3^7∣v) :
    2*start v%period 18 7=address := by
  have bin : 81*v ≡ 81*9415035 [MOD 2^13] := by
    unfold exitValue at bits
    have a : 81*v+21 ≡ 0 [MOD 2^13] :=
      Nat.modEq_zero_iff_dvd.mpr (by simpa only [Nat.add_assoc] using bits)
    exact Nat.ModEq.add_right_cancel' 21 (a.trans (by decide))
  have cop : Nat.Coprime (2^13) 81 := by decide
  have m : v ≡ 9415035 [MOD 2^13*3^7] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2^13) (3^7))).mp
      ⟨bin.cancel_left_of_coprime cop, (Nat.modEq_zero_iff_dvd.mpr trits).trans (by decide)⟩
  have same : 2*start v ≡ 2*start 9415035 [MOD period 18 7] :=
    ((m.mul_left' 32).add_right 7).mul_left' 2
  exact same.trans (by decide : 2*start 9415035 ≡ address [MOD period 18 7])

/-- Both caps are independent of the floor. In particular they may
be set after fixing the rise length to three and the pair clock to nine. -/
theorem retained {z : ℕ} (pos : 0<z) (H J floor : ℕ) :
    ∃ k>floor, 2*k%period 18 7=address ∧ Meet k z ∧
      (∀ h, Box (2*k) (2*k+1) h ↔ 9≤h) ∧ Clear k H J := by
  obtain ⟨v,big,tri,bin,meet,time,none⟩ := delayed pos H J 13 7 floor
  exact ⟨_,by unfold start;omega,location bin tri,meet,time,none⟩

theorem one_cell (H J floor : ℕ) : CollatzTarget ↔
    ∀ k>floor, 2*k%period 18 7=address →
      (∀ h, Box (2*k) (2*k+1) h ↔ 9≤h) → Clear k H J → Good (2*k) := by
  constructor
  · exact fun all k big _ _ _ => .inl (all _ (by omega))
  intro rule z pos
  obtain ⟨k,big,loc,meet,time,none⟩ := retained pos H J floor
  have reach := rule k big loc time none
  obtain ⟨i,_,j,_,hit⟩ := (time 9).mpr le_rfl
  have same : Meet (2*k) (2*k+1) := ⟨i,j,hit⟩
  have low : Meet (2*k) k := ⟨1,0,by simp [collatzStep]⟩
  exact (low.trans meet).reachesOne_iff.mp (reach.elim id same.reachesOne_iff.mpr)

end CollatzMarks.AfterTurn
