import CollatzMarks.Full158.Groups
import CollatzMarks.Full158.Offer

/-! Verified inputs to the first meetings at three and nineteen.
Three lifts of each earlier residue still work at the new price. -/
namespace CollatzMarks.Full158
open Route Allowance
variable {t : ℕ}

def fastList : List (ℕ × ℕ × ℕ) :=
  [(260,2298560633,21),(269,2378097065,21),(342,3023225897,21),(350,1546962473,20),
   (431,3809752829,21),(506,4472556425,21),(620,5480017889,21),(670,5921886953,21)]

def lateList : List (ℕ × ℕ × ℕ) :=
  [(114,1008302969,30),(123,1087839401,30),(204,901833641,29),(285,2519495165,30),
   (360,3182298761,30),(474,4189760225,30),(524,4631629289,30),(561,4958612393,30)]

def find (target : Line) (b L r : ℕ) (item : ℕ × ℕ × ℕ) :=
  decide (r=item.1) && offer target b L r item.2.1 item.2.2

set_option maxRecDepth 8192 in
theorem candidates :
    (∀ r ∈ at3, r%243=53 ∨ fastList.any (find third 1 3072 r)=true) ∧
    (∀ r ∈ at19, r%243=150 ∨ lateList.any (find cut19 8 6 r)=true) := by
  decide +kernel

theorem by_three (row : t%729 ∈ at3) : Side.By t 12 3 := by
  rcases candidates.1 _ row with old|new
  · rw [Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 729)] at old
    exact ClockGap.earlier_price (by decide : 11 ≤ 12) ((fast_time old 3).mpr le_rfl)
  obtain ⟨a,_,ok⟩ := List.any_eq_true.mp new
  rw [find,Bool.and_eq_true] at ok
  have yes := accept_offer ok.2 (three (729*(t/729)+t%729))
  rwa [Nat.div_add_mod] at yes

theorem by_nineteen (row : t%729 ∈ at19) : Side.By t 12 19 := by
  rcases candidates.2 _ row with old|new
  · rw [Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 729)] at old
    exact ClockGap.earlier_price (by decide : 11 ≤ 12) ((late_time old 19).mpr le_rfl)
  obtain ⟨a,_,ok⟩ := List.any_eq_true.mp new
  rw [find,Bool.and_eq_true] at ok
  have yes := accept_offer ok.2 (nineteen (729*(t/729)+t%729))
  rwa [Nat.div_add_mod] at yes

end CollatzMarks.Full158
