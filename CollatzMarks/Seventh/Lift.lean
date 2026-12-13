import CollatzMarks.Seventh.Price

/-! The ordinary lift has the same comparison at every higher
index after recording two more trits. -/
namespace CollatzMarks.Seventh
open VisitRay Thin
variable {s k d : ℕ}

theorem period9 (low : 0<s) (price : d=13 ∨ d=14) (k : ℕ) :
    By (branch s k) d 7 ↔ By (branch s (k%9)) d 7 := by
  let u := s+729*(k%9)
  let base := start 231413 u
  have high : 4478976 < base := by unfold base start u;omega
  have mark : base%12=5 := by unfold base start;omega
  have change : base = target 231413 0 7 (11664*u) := by
    rw [target,show stride 231413 0 7=384 by decide +kernel]
    unfold base start;ring
  have count : Reverse.oddMoves base 7=2 := by
    rw [change,(shift 231413 7 0 (11664*u)).2]
    decide +kernel
  have len : halves base 7=5 := by rw [halves,count]
  obtain ⟨a,mult⟩ : ∃ a, stride base d 7*a=3265173504*9 := by
    rw [stride,len]
    rcases price with h|h
    · exact ⟨48,by rw [h];decide +kernel⟩
    exact ⟨16,by rw [h];decide +kernel⟩
  have eq : target base d 7 (a*(k/9)) = branch s k := by
    rw [target,←Nat.mul_assoc,mult]
    unfold base u branch start;omega
  have test := fixed610 mark high (show d≤305 by omega) (by decide : 7≤610) (a*(k/9))
  rw [eq] at test
  exact test

theorem costs (ok : s∈indices) (k : ℕ) :
    (By (branch s k) 13 7 ↔ firstPrice s k=13) ∧
    (By (branch s k) 14 7 ↔ firstPrice s k≠0) := by
  have low : 0<s := by clear * - ok;simp [indices] at ok;omega
  have same : firstPrice s (k%9)=firstPrice s k := by
    simp only [firstPrice,Nat.mod_mod_of_dvd k (by decide : 3∣9),Nat.mod_mod]
  rw [period9 low (Or.inl rfl) k,period9 low (Or.inr rfl) k,←probe_iff,←probe_iff]
  have h := measured s ok (k%9) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rwa [same] at h

theorem more {n a b i : ℕ} (le : a≤b) (hit : By n a i) : By n b i := by
  obtain ⟨p,small,j,m,eq,fee⟩ := (at_base ..).mp hit
  exact (at_base ..).mpr ⟨p,small,j,m,eq,by omega⟩

/-- The first price through tick seven at the exceptional index.
Even a longer visitor clock never pays less. -/
theorem outlier (k d : ℕ) :
    By (1617141749+3265173504*k) d 7 ↔ (if k%3=2 then 14 else 13) ≤ d := by
  have eq : 1617141749+3265173504*k=branch 361 k := by unfold branch start;ring
  rw [eq]
  have ok : 361∈indices := by decide +kernel
  obtain ⟨a,b⟩ := costs ok k
  have miss := below ok k
  by_cases last : k%3=2
  · simp [firstPrice,last] at a b
    rw [if_pos last]
    exact ⟨fun h => by by_contra! lo;exact a (more (by omega) h),fun h => more h b⟩
  simp [firstPrice,last] at a
  rw [if_neg last]
  exact ⟨fun h => by by_contra! lo;exact miss (more (by omega) h),fun h => more h a⟩

theorem at14 (t : ℕ) :
    ¬By (start 231413 t) 14 7 ↔
      t%729∈indices ∧ firstPrice (t%729) (t/729)=0 := by
  have eq : branch (t%729) (t/729) = start 231413 t := by rw [branch,Nat.mod_add_div]
  constructor
  · intro no
    have h := (fourteen t).mp (fun yes => no (more (by decide) yes))
    refine ⟨h,?_⟩
    by_contra ne
    exact no (eq ▸ (costs h (t/729)).2.mpr ne)
  rintro ⟨h,zero⟩ hit
  exact (costs h (t/729)).2.mp (by rwa [eq]) zero

theorem narrow_index {t : ℕ} (bad : LeastFailingReturn (start 231413 t)) : t%27=7 := by
  have no : ¬By (start 231413 t) 14 7 := by
    rintro ⟨p,low,mark,i,_,j,hit,_⟩
    exact bad.no_smaller_meeting low mark ⟨i,j,hit.symm⟩
  obtain ⟨mem,price⟩ := (at14 t).mp no
  have diff : t%729≠361 := by
    intro eq
    rw [eq,firstPrice] at price
    split_ifs at price
    all_goals omega
  have table : ∀ s ∈ indices, s≠361 → s%27=7 := by decide +kernel
  rw [←Nat.mod_mod_of_dvd t (by decide : 27∣729)]
  exact table _ mem diff

end CollatzMarks.Seventh
