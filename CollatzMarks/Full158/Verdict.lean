import CollatzMarks.Full158.Horizon

/-! Remove the ternary restriction from the complete deadline
answer on the 237-bit class at allowances zero through eleven. -/
namespace CollatzMarks.Full158
open ClockGap First158 Reverse Entrance
open private even_stop enough preceding from CollatzMarks.First158.Bit
variable {t d h : ℕ}

def scope (t : ℕ) := t%2^237=index%2^237
def right (t : ℕ) := t%2^238=index

theorem to_scope (row : right t) : scope t :=
  (short_class t).mp (previous ((full_class t).mpr row))

theorem previous_cut (bits : scope t) : segmentAt 158 78 t := by
  have seg := (short_class _).mpr bits
  exact ⟨seg.1,(pow_dvd_pow 2 (by decide : 78 ≤ 79)).trans seg.2⟩

theorem odd_back (bits : scope t) (odd : ¬right t) (yes : Side.By t d 415) :
    Side.By t d 414 := by
  have seg := (short_class _).mpr bits
  have last : ¬2 ∣ (collatzStep^[415]) (Side.home t) :=
    fun h => odd ((full_class _).mp ((even_stop seg).mpr h))
  obtain ⟨p,lt,mark,hit⟩ := yes
  rw [at_last] at hit
  obtain ⟨j,go,pay⟩ := hit
  obtain ⟨b,h,cost⟩ := preceding (lt.trans_le (enough seg)) last go
  have pre := previous_cut bits
  have a : oddMoves (Side.home t) 414=166 := (fall_at pre).2
  have z : oddMoves (Side.home t) 415=166 := (fall_at seg).2
  have prev : (collatzStep^[414]) (Side.home t)=2*((collatzStep^[415]) (Side.home t)) := by
    have eq := (fall_at pre).1.symm.trans (fall_at seg).1
    rw [show 79=78+1 by decide,pow_succ 2 78,Nat.mul_assoc] at eq
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) eq
  exact ⟨p,lt,mark,414,le_rfl,b,h.trans prev.symm,by rw [cost,a,←z]; exact pay⟩

theorem through_414 (bits : scope t) (dl : d ≤ 11) (le : h ≤ 414) :
    Side.By t d h ↔ early t d h :=
  fall_answers (previous_cut bits) (by decide) dl le

theorem complete (bits : scope t) (dl : d ≤ 11) (le : h ≤ 415) :
    Side.By t d h ↔ early t d h ∨ (h=415 ∧ 6 ≤ d ∧ right t) := by
  rcases lt_or_eq_of_le le with before|rfl
  · rw [through_414 bits dl (by omega)]
    simp [before.ne]
  by_cases row : right t
  · rw [First158.charge row]
    simp only [row,and_true,true_and]
    unfold early; omega
  have back : Side.By t d 415 ↔ Side.By t d 414 :=
    ⟨odd_back bits row, by_later (by decide)⟩
  rw [back,through_414 bits dl le_rfl]
  simp [row,early]

def firstTime (t d : ℕ) :=
  if d=11 ∧ t%243=53 then 3 else if d=11 ∧ t%243=150 then 19 else 415

theorem positive (row : right t) (price : 6 ≤ d) (dl : d ≤ 11) (h : ℕ) :
    Side.By t d h ↔ firstTime t d ≤ h := by
  rcases le_total h 415 with le|late
  · rw [complete (to_scope row) dl le]
    simp only [row,and_true]
    unfold early firstTime; split_ifs <;> omega
  have yes := (First158.charge row _).mpr price
  exact iff_of_true (by_later late yes) (by unfold firstTime; split_ifs <;> omega)

theorem standard (row : right t) (price : 6 ≤ d) (dl : d ≤ 10) (h : ℕ) :
    Side.By t d h ↔ 415 ≤ h := by
  rw [positive row price (by omega),firstTime]
  split_ifs <;> omega

theorem at_eleven (row : right t) (h : ℕ) :
    Side.By t 11 h ↔ (if t%243=53 then 3 else if t%243=150 then 19 else 415) ≤ h := by
  simpa [firstTime] using positive row (by decide : 6 ≤ 11) le_rfl h

theorem at_137 (row : right t) (tag : t%243=137) (h : ℕ) :
    Side.By t 11 h ↔ 415 ≤ h := by rw [at_eleven row,tag]; simp

end CollatzMarks.Full158
