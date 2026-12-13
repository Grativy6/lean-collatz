import CollatzMarks.Second.Receipts

/-! All candidate addresses through thirteen extra odd moves,
including overlaps with earlier arrivals. -/
namespace CollatzMarks.Second
open IntervalMap Entrance PairArrival ExitBudget
variable {n r s d : ℕ}

def Route (n r d : ℕ) :=
  (r=2 ∧ first.any (Row.matches n d)=true) ∨
  (r=3 ∧ third.any (Row.matches n d)=true)

private theorem shadowed (paid : duplicate.any (Row.matches n d)=true) :
    first.any (Row.matches n d)=true := by
  have h : 12≤d ∧ n%531441=282327 := by simpa [duplicate,Row.matches] using paid
  have low : n%177147=105180 := by
    rw [←Nat.mod_mod_of_dvd n (by decide : 177147∣531441),h.2]
  refine List.any_eq_true.mpr ⟨⟨11,105180,11,77823⟩,by simp [first],?_⟩
  rw [Row.matches,decide_eq_true_eq]
  exact ⟨by dsimp;omega,low⟩

theorem classification (h : Runs n r s) (large : 7≤n) (cap : d≤13) :
    HasLater n r s d ↔ Has n r d ∨ Route n r d := by
  rw [has_iff h cap,
    sender_iff checked.1 (.inl rfl) (by decide) large cap,
    sender_iff checked.2.1 (.inr rfl) (by decide) large cap,
    sender_iff checked.2.2 (.inr rfl) (by decide) large cap]
  refine or_congr_right ?_
  constructor
  · rintro (⟨eq,_,yes⟩|⟨eq,_,yes⟩|⟨eq,_,yes⟩)
    · exact .inl ⟨eq,yes⟩
    · exact .inl ⟨eq,shadowed yes⟩
    exact .inr ⟨eq,yes⟩
  rintro (⟨eq,yes⟩|⟨eq,yes⟩)
  · refine .inl ⟨eq,?_,yes⟩
    obtain ⟨z,mem,hit⟩ := List.any_eq_true.mp yes
    have price : 11≤z.fee :=
      (show ∀ p∈first, 11≤p.fee by decide +kernel) z mem
    exact price.trans (decide_eq_true_eq.mp hit).1
  refine .inr (.inr ⟨eq,?_,yes⟩)
  simp [third,Row.matches] at yes
  exact yes.1

theorem eleven (h : Runs n r s) (large : 7≤n) :
    HasLater n r s 11 ↔ Has n r 11 ∨ (r=2 ∧ n%177147=105180) := by
  rw [classification h large (by decide)]
  simp [Route,first,third,Row.matches]

def gains : List ℕ :=
  [105180,282327,459474,400425,361059,511962,81123,325338,311001,124296,
    176973,389238,176454]

private theorem lifts (n : ℕ) :
    n%177147=105180 ↔ n%531441=105180 ∨ n%531441=282327 ∨ n%531441=459474 := by
  constructor
  · intro low
    have small := Nat.mod_lt n (by decide : 0<531441)
    have eq := Nat.mod_add_div (n%531441) 177147
    rw [Nat.mod_mod_of_dvd _ (by decide : 177147∣531441),low] at eq
    generalize n%531441/177147=i at eq
    have le : i≤2 := by clear * - small eq;omega
    rw [←eq];interval_cases i <;> decide
  intro h
  rw [←Nat.mod_mod_of_dvd n (by decide : 177147∣531441)]
  rcases h with e|e|e <;> rw [e]

theorem twelve_routes (lo : 12≤d) :
    Route n r d ↔
      (r=2 ∧ (n%531441∈gains ∨ n%531441=211745)) ∨
      (r=3 ∧ n%531441=141163) := by
  have lower : 11≤d := by omega
  simp [Route,first,third,Row.matches,lo,lower,gains,lifts,or_assoc]

end CollatzMarks.Second
