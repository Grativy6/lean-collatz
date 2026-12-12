import CollatzMarks.FirstCheckpoint.Rules

/-! Exact digit costs for preserving the negative answers at the
original example. The three questions use the same ordinary rule. -/
namespace CollatzMarks.FirstCheckpoint
open AfterTurn

variable {u d t : ℕ}

theorem label_eq {a b : ℕ} (eq : a ≡ b [MOD 3^d]) :
    label a ≡ label b [MOD 3^d] := (eq.mul_left _).add_left _

theorem quiet (div : 9∣u) : Clear (lane u) 179 42 := by
  rw [clean,before_180 le_rfl (by decide)]
  have mult : label u%9=0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_add (by decide : 9∣20708686956168) (dvd_mul_of_dvd_right div _)
  have nine : label u%19683%9=0 := (Nat.mod_mod_of_dvd _ (by decide : 9∣19683)).trans mult
  have seven : label u%2187%9=0 := (Nat.mod_mod_of_dvd _ (by decide : 9∣2187)).trans mult
  simp only [earlyAny,extra,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem quiet_five (div : 3∣u) : MarkedClear (lane u) 179 42 := by
  rw [marked_clean,before_five (.inl le_rfl) le_rfl]
  have mult : label u%3=0 := Nat.mod_eq_zero_of_dvd
    (dvd_add (by decide : 3∣20708686956168) (dvd_mul_of_dvd_right div _))
  have hit : label u%59049%3=0 := (Nat.mod_mod_of_dvd _ (by decide : 3∣59049)).trans mult
  unfold earlyFive;omega

theorem direct (code : u ≡ 2166 [MOD 3^9]) : AnyHit (lane u) 0 41 := by
  rw [any_iff (by decide) (by decide)]
  have eq : label u%19683=13566 := (label_eq code).trans (by decide : label 2166 ≡ 13566 [MOD 3^9])
  exact .inl (.inl ⟨eq,le_rfl⟩)

theorem exception (code : u ≡ 14987 [MOD 3^10]) : FiveHit (lane u) 1 42 := by
  rw [five_iff (by decide) (by decide)]
  have eq : label u%59049=53464 := (label_eq code).trans (by decide : label 14987 ≡ 53464 [MOD 3^10])
  exact .inl ⟨eq,le_rfl,le_rfl⟩

theorem bit (known : 3∣u) : FiveHit (lane u) 180 42 ↔ u%2=0 := by
  rw [five_iff le_rfl le_rfl]
  have no := marked_clean.mp (quiet_five known)
  rw [before_five (.inl le_rfl) le_rfl] at no
  have bad : ¬earlyFive (label u) 180 42 := fun h => no ⟨h.1,by decide,h.2.2⟩
  simp [bad]

/-- For any binary depth and any positive component, choose a
prescribed extra ternary reading of the index and a high floor. -/
theorem choose {z : ℕ} (pos : 0<z) (b r d c floor : ℕ) :
    ∃ u>floor, u ≡ r [MOD 2^b] ∧ u ≡ c [MOD 3^d] ∧ Meet (lane u) z := by
  let cp := ((by decide : Nat.Coprime 2 3).pow_left b).pow_right d
  let a := Nat.chineseRemainder cp r c
  obtain ⟨v,large,_,hit⟩ :=
    Progression.meets_every_address pos (111+b) (7+d) (lane a.val) (floor+1)
  refine ⟨a.val+2^b*3^d*v,?_,?_,?_,?_⟩
  · have := Nat.le_mul_of_pos_left v (by positivity : 0<2^b*3^d)
    omega
  · exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) v)).trans a.property.1
  · exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) v)).trans a.property.2
  convert hit using 1
  unfold lane source
  rw [pow_add 2 111,pow_add 3 7];ring

/-- The lane itself contributes seven trits, so depths two and one
here mean nine and eight trits of the starting integer respectively. -/
theorem depth_any (d : ℕ) : (∀ u, 3^d∣u → Clear (lane u) 179 42) ↔ 2≤d := by
  refine ⟨?_,fun le _ div => quiet ((pow_dvd_pow _ le).trans div)⟩
  intro all
  by_contra! low
  have yes := direct (show 2166 ≡ 2166 [MOD 3^9] from .refl _)
  exact clean.mp (all 2166 ((pow_dvd_pow 3 (by omega : d≤1)).trans (by decide)))
    (yes.extend (by decide) (by decide))

theorem depth_five (d : ℕ) :
    (∀ u, 3^d∣u → MarkedClear (lane u) 179 42) ↔ 1≤d := by
  refine ⟨?_,fun le _ div => quiet_five ((pow_dvd_pow _ le).trans div)⟩
  intro all
  by_contra! low
  have yes := exception (show 14987 ≡ 14987 [MOD 3^10] from .refl _)
  exact marked_clean.mp (all 14987 (by rw [show d=0 by omega];simp))
    (yes.extend (by decide) le_rfl)

end CollatzMarks.FirstCheckpoint
