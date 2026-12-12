import FirstClockBoard

/-! A decision using finitely many residue classes for a bounded forward
window exists exactly when every quotient succeeds within the window. -/
namespace CollatzMarks.Reverse.RoomA

def byTime (n F : ℕ) := ∃ i ≤ F, atTime n i

/-- A meeting witness can follow the original path for any further time. -/
theorem byTime_iff_atEnd (n F : ℕ) : byTime n F ↔ atTime n F := by
  constructor
  · rintro ⟨i,hi,p,hp,h5,j,eq⟩
    refine ⟨p,hp,h5,F-i+j,?_⟩
    rw [Function.iterate_add_apply, ← eq, ← Function.iterate_add_apply, Nat.sub_add_cancel hi]
  · exact fun h ↦ ⟨F, le_rfl, h⟩

/-- A visit to one also meets the fixed smaller checkpoint 5, on its fifth step. -/
theorem one_gives_meeting (k i : ℕ) (hit : (collatzStep^[i]) (home k) = 1) :
    atTime (home k) i := by
  exact ⟨5,by unfold home; omega,by decide,5,hit.trans (by decide)⟩

/-- An arbitrary positive arithmetic tail in a single residue contains a direct
success. A residue-only decision procedure must therefore reply yes on every class.
This remains true even if the tail begins at B. -/
theorem residue_decider_iff (F B : ℕ) {m : ℕ} (hm : 0 < m) :
    (∃ classify : ℕ → Prop, ∀ k ≥ B, byTime (home k) F ↔ classify (k%m)) ↔
      ∀ k ≥ B, byTime (home k) F := by
  constructor
  · rintro ⟨classify, correct⟩ k hk
    obtain ⟨a, h, family⟩ := inside_every_progression k hm
    let q := k + m*(a+3^h*0)
    have hq : B ≤ q := by unfold q; omega
    have equal : q%m=k%m := by unfold q; rw [Nat.add_mul_mod_self_left]
    have direct : HasAncestor (home q) := family 0
    obtain ⟨p, hp, h5, j, hj⟩ := direct
    apply (correct k hk).2
    rw [← equal]
    exact (correct q hq).1 ⟨0, Nat.zero_le _, p, hp, h5, j, hj.symm⟩
  · exact fun all ↦ ⟨fun _ ↦ True, fun k hk ↦ ⟨fun _ ↦ trivial, fun _ ↦ all k hk⟩⟩

theorem no_short_decider {m F : ℕ} (hm : 0 < m) (short : F < 55) :
    ¬ ∃ classify : ℕ → Prop, ∀ k ≥ 1, byTime (home k) F ↔ classify (k%m) := by
  intro h
  obtain ⟨i, hi, p, hp, h5, j, meet⟩ := (residue_decider_iff F 1 hm).1 h 1 le_rfl
  exact first_meeting_one.1 i (lt_of_le_of_lt hi short) p hp h5 j meet

/-- Staying inside k ≥ 1, an explicit above-floor failure works even for the
combined test in which reaching 1 is an allowed certificate. -/
theorem no_short_uniform {F : ℕ} (short : F < 55) :
    ¬ ∀ k ≥ 1, ∃ i ≤ F, (collatzStep^[i]) (home k) = 1 ∨ atTime (home k) i := by
  intro h
  obtain ⟨i, hi, result⟩ := h 1 le_rfl
  have visited : atTime (home 1) i := result.elim (one_gives_meeting 1 i) id
  obtain ⟨p,hp,h5,j,hit⟩ := visited
  exact first_meeting_one.1 i (lt_of_le_of_lt hi short) p hp h5 j hit

#print axioms byTime_iff_atEnd
#print axioms residue_decider_iff
#print axioms no_short_decider
#print axioms no_short_uniform

end CollatzMarks.Reverse.RoomA
