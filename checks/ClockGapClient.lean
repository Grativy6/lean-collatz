import CollatzMarks.ClockGap.Survivors

/-! Read the clock gap and distinguish the price of an exact
deadline from the identity of the visitor. -/
namespace ClockGapClient
open CollatzMarks ClockGap Side

def specimen : ℕ :=
  354524122737659544555506003247190216336467639315498940855120220681153582557217773215129967711731685834476912126802636759305140201435286382103573

theorem concrete : selected 158 0 specimen := by unfold selected;decide +kernel

theorem any_checkpoint :
    ¬By specimen 6 386 ∧ By specimen 6 415 ∧ By specimen 0 431 :=
  ⟨(at_158 concrete).1,(at_158 concrete).2.1,(at_158 concrete).2.2.1⟩

theorem fixed_checkpoint (d : ℕ) (lo : 6≤d) (hi : d≤239) (h : ℕ) :
    Entrance.Seen (visitor specimen) (home specimen) d h ↔ 415≤h :=
  first158 concrete lo hi h

theorem one_pair :
    ∀ i≤415, ∀ j≤430, (collatzStep^[i]) (home specimen)=
      (collatzStep^[j]) (visitor specimen) ↔ i=415 ∧ j=430 := corner158 concrete

theorem whole_class (m : ℕ) :
    let t := specimen+2^478*m
    (collatzStep^[415]) (home t)=(collatzStep^[430]) (visitor t) ∧
      Reverse.oddMoves (home t) 415=166 ∧ Reverse.oddMoves (visitor t) 430=172 := by
  have yes := every_lift concrete m
  rw [show 2^(158+(width 158+2))*3^0=2^478 by decide +kernel] at yes
  exact at158 yes

theorem charge_changes {a b : ℕ} (x : selected 12 0 a) (y : selected 15 0 b) :
    (∀ h, By a 6 h ↔ 51≤h) ∧ (∀ h, By b 6 h ↔ 57≤h) ∧
    By a 0 51 ∧ ¬By b 5 57 ∧ By b 6 57 := by
  have firstA := quoted (s:=7) (d:=0) x (by decide)
  have firstB := quoted (s:=7) (d:=6) y (by decide)
  exact ⟨firstA.1,firstB.1,(firstA.2 0).mpr le_rfl,
    fun h => (by decide : ¬6≤5) ((firstB.2 5).mp h),(firstB.2 6).mpr le_rfl⟩

theorem not_a_deadline {s : ℕ} (row : selected 137 0 s) :
    ¬By s 6 336 ∧ By s 0 377 := inside row (by decide)

def shortIndex : ℕ := 340861967629252172858031802508078165085237597743218732974761629502196757

/-- All 240 discarded high bits can vary independently. -/
theorem widened (u : ℕ) :
    LocalFloor.Return (home (shortIndex+2^238*u)) := by
  apply broad (t:=specimen) (s:=79) concrete (by decide) (by decide) (by decide)
  · rw [six (by decide) le_rfl];decide +kernel
  change (shortIndex+2^238*u)%2^238=specimen%2^238
  rw [Nat.add_mul_mod_self_left];decide +kernel

/-- The last remaining bit really controls this alignment. -/
theorem boundary_bit (u : ℕ) :
    fresh (home (shortIndex+2^237*u)) (visitor (shortIndex+2^237*u)) 415 ↔ u%2=0 := by
  have yes : locate 158=some (158+79) := (six (by decide) le_rfl).trans (by decide)
  have low : shortIndex+2^237*u ≡ specimen [MOD 2^237] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_right ..)).trans
      (by decide +kernel : shortIndex ≡ specimen [MOD 2^237])
  have eq := one_more_bit concrete (by decide) (by decide) (by decide) yes low
  have old : specimen ≡ shortIndex [MOD 2^238] := by decide +kernel
  apply eq.trans
  rw [show 158+79+1=238 by decide]
  have iff : shortIndex+2^237*u ≡ specimen [MOD 2^238] ↔
      shortIndex+2^237*u ≡ shortIndex [MOD 2^238] :=
    ⟨fun h => h.trans old,fun h => h.trans old.symm⟩
  rw [iff,Nat.add_modEq_left_iff,show 238=237+1 by decide,pow_succ]
  exact ⟨fun h => Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) h),
    fun h => Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero h)⟩

example : (remainingCells 352).card=leaves := residual

#print axioms ClockGapClient.boundary_bit
#print axioms CollatzMarks.ClockGap.coverage
#print axioms CollatzMarks.ClockGap.each_parent
#print axioms CollatzMarks.ClockGap.residual
#print axioms ClockGapClient.any_checkpoint
#print axioms ClockGapClient.one_pair
#print axioms ClockGapClient.whole_class
#print axioms ClockGapClient.charge_changes
#print axioms CollatzMarks.ClockGap.window
#print axioms CollatzMarks.ClockGap.arbitrary
#print axioms CollatzMarks.ClockGap.throughout

end ClockGapClient
