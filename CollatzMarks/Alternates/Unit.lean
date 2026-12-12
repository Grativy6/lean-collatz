import CollatzMarks.Alternates.Digits

/-! Price alone does not make a return eligible for the least
unit argument. One additional trit suffices for that question. -/
namespace CollatzMarks.Alternates
open ClockCheck

def usable (i : Row) (d : ℕ) := (2*d+ordinaryBase i)%3≠0
instance (i : Row) (d : ℕ) : Decidable (usable i d) := by unfold usable;infer_instance

def saves (q : ℕ) := fits false q ∧ usable (row q) (nextThree q)
instance (q : ℕ) : Decidable (saves q) := by unfold saves;infer_instance

theorem right_trit (q : ℕ) :
    (quoteFor false q)%3≠0 ↔ usable (row q) (nextThree q) := by
  change (2^103*(q/3^41)+ordinaryBase (row q))%3≠0 ↔
    (2*(q/3^41%27)+ordinaryBase (row q))%3≠0
  rw [Nat.add_mod,Nat.mul_mod (2^103),show (2:ℕ)^103%3=2 by decide +kernel]
  omega

theorem save_iff (q : ℕ) :
    saves q ↔ ∃ p j, Can q p j ∧ p%3≠0 := by
  constructor
  · rintro ⟨yes,h⟩
    exact ⟨_,_,plain_iff.mpr ⟨yes,rfl,rfl⟩,(right_trit q).mpr h⟩
  rintro ⟨p,j,win,unit⟩
  obtain ⟨yes,rfl,rfl⟩ := plain_iff.mp win
  exact ⟨yes,(right_trit q).mp unit⟩

theorem included {q : ℕ} (yes : fits true q) : saves q := by
  obtain ⟨fine,sub⟩ := (refine_cost q).mp yes
  refine ⟨fine,?_⟩
  rw [sub]
  generalize row q=i
  cases i <;> unfold usable <;> decide +kernel

def count (i : Row) :=
  let digits := List.range 27
  (digits.countP (fun d => decide (usable i d)),
    digits.countP (fun d => decide (usable i d ∧ d≠digit i)),
    digits.countP (fun d => d==digit i))

theorem counts (i : Row) : count i=(18,17,1) := by
  cases i <;> decide +kernel

def indexAt (i : Row) (s : ℕ) := code i+3^41*s

theorem classify (i : Row) (t : ℕ) :
    let q := indexAt i t
    fits false q ∧ (saves q ↔ usable i t) ∧ (fits true q ↔ t%27=digit i) := by
  obtain ⟨select,yes,m⟩ := address i t
  refine ⟨yes,?_,m⟩
  dsimp only [indexAt,saves]
  rw [and_iff_right yes,select,nextThree,Nat.add_mul_div_left _ _ (by decide : 0<3^41),
    Nat.div_eq_of_lt (raw i).1,zero_add]
  unfold usable;omega

/-- Agreement on 43 low trits and both cheaper yes/no decisions
can still hide the marked answer. -/
theorem boundary (i : Row) :
    let q := indexAt i (digit i)
    let p := indexAt i (digit i+9)
    q ≡ p [MOD 3^43] ∧ saves q ∧ saves p ∧ fits true q ∧ ¬fits true p := by
  intro q p
  have le : digit i<27 := (raw i).2.1
  have yes : fits true q := (classify i (digit i)).2.2.mpr (Nat.mod_eq_of_lt le)
  have pay : usable i (digit i) := (classify i _).2.1.mp (included yes)
  refine ⟨?_,included yes,(classify i _).2.1.mpr ?_,yes,?_⟩
  · have e : p=q+3^43 := by unfold p q indexAt;ring
    rw [e]
    exact (show q+3^43 ≡ q [MOD 3^43] by simp [Nat.ModEq]).symm
  · unfold usable at *;omega
  intro h
  have := (classify i (digit i+9)).2.2.mp h
  omega

theorem excludes {q : ℕ} (yes : saves q) : ¬LeastUnitFailure (original q) := by
  intro bad
  obtain ⟨p,j,⟨⟨lt,first⟩,_⟩,unit⟩ := (save_iff q).mp yes
  exact bad.no_meeting lt unit ⟨_,_,first.1⟩

end CollatzMarks.Alternates
