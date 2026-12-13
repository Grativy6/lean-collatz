import CollatzMarks.Full158.Fibres
import CollatzMarks.Full158.Complete

/-! Exact existence tests for a positive or a negative answer.
If both bits are present, each has arbitrarily large witnesses.
If neither bit is present, the supplied remainder is unreachable. -/
namespace CollatzMarks.Full158
variable {m z d h t r : ℕ} {bit yes : Bool}

def fits (m z : ℕ) (bit : Bool) (r : ℕ) : Bool :=
  z % (m.gcd (2^250)) == Side.home (arm bit) % (m.gcd (2^250)) &&
  z % (m.gcd (3^13)) == Side.home r % (m.gcd (3^13))

def outcome (d h : ℕ) (bit : Bool) (r : ℕ) : Bool :=
  (d == 12 && decide (r=706 ∨ (r ∈ at3 ∧ 3 ≤ h) ∨ (r ∈ at19 ∧ 19 ≤ h))) ||
  (d == 11 && ((r%243 == 53 && decide (3 ≤ h)) || (r%243 == 150 && decide (19 ≤ h)))) ||
  (h == 415 && decide (6 ≤ d) && bit)

def possible (m z d h : ℕ) (yes : Bool) : Bool :=
  [false,true].any fun bit => (List.range 729).any fun r =>
    fits m z bit r && outcome d h bit r == yes

theorem fits_iff : fits m z bit r=true ↔ Fits m z bit r := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq,Fits,Nat.ModEq]

theorem outcomes (dl : d ≤ 12) (time : h ≤ 415)
    (bin : t%2^238=arm bit) (tri : t%729=r) :
    outcome d h bit r=true ↔ Side.By t d h := by
  obtain ⟨ok,eq⟩ := on_arm bin
  by_cases twelve : d=12
  · subst d
    rw [complete12 ok time,eq,early12,tri]
    simp [outcome]
  have low := Nat.mod_mod_of_dvd t (by decide : 243 ∣ 729)
  rw [tri] at low
  rw [complete ok (by omega) time,eq,early,←low]
  simp [outcome,twelve,and_assoc]

theorem same_answer (dl : d ≤ 12) (time : h ≤ 415)
    (bin : t%2^238=arm bit) (tri : t%729=r) :
    outcome d h bit r=yes ↔ (Side.By t d h ↔ yes=true) := by
  rw [←outcomes dl time bin tri]
  cases yes <;> simp

theorem possible_iff (pos : 0 < m) (small : z < m) (dl : d ≤ 12)
    (time : h ≤ 415) (yes : Bool) (floor : ℕ) :
    possible m z d h yes=true ↔
      ∃ t, floor ≤ Side.home t ∧ scope t ∧ Side.home t%m=z ∧ (Side.By t d h ↔ yes=true) := by
  simp only [possible,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq,fits_iff]
  constructor
  · rintro ⟨bit,_,r,lo,fits,answer⟩
    obtain ⟨t,large,record,bin,tri⟩ := realize pos small lo fits floor
    exact ⟨t,large,(on_arm bin).1,record,(same_answer dl time bin tri).mp answer⟩
  rintro ⟨t,_,ok,record,answer⟩
  obtain ⟨bit,bin⟩ := both_arms ok
  exact ⟨bit,by cases bit <;> simp,t%729,Nat.mod_lt _ (by decide),
    feasible record bin rfl,(same_answer dl time bin rfl).mpr answer⟩

end CollatzMarks.Full158
