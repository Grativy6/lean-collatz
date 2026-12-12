import CollatzMarks.FirstCheckpoint.Early

/-! The cost of contact during the first two observations. The
reverse clock can vary independently up to 42. -/
namespace CollatzMarks.FirstCheckpoint
open AfterTurn

def AnyHit (n T J : ℕ) :=
  ∃ p<n, ∃ i≤T, ∃ j≤J, (collatzStep^[i]) n=(collatzStep^[j]) p

def FiveHit (n T J : ℕ) :=
  ∃ p<n, p%12=5 ∧ ∃ i≤T, ∃ j≤J, (collatzStep^[i]) n=(collatzStep^[j]) p

theorem clean {n T J : ℕ} : Clear n T J ↔ ¬AnyHit n T J := by
  unfold Clear AnyHit
  simp only [not_exists,not_and,ne_eq]

theorem marked_clean {n T J : ℕ} : MarkedClear n T J ↔ ¬FiveHit n T J := by
  unfold MarkedClear FiveHit
  simp only [not_exists,not_and,ne_eq]

variable {n q T J i j : ℕ}

theorem AnyHit.extend (yes : AnyHit n i j) (a : i≤T) (b : j≤J) : AnyHit n T J := by
  obtain ⟨p,lt,u,l,v,h,eq⟩ := yes
  exact ⟨p,lt,u,l.trans a,v,h.trans b,eq⟩

theorem FiveHit.extend (yes : FiveHit n i j) (a : i≤T) (b : j≤J) : FiveHit n T J := by
  obtain ⟨p,lt,res,u,l,v,h,eq⟩ := yes
  exact ⟨p,lt,res,u,l.trans a,v,h.trans b,eq⟩

def extra := [13965,12358,3649,1705,11506,3622,4927,10751]

def earlyAny (q T J : ℕ) :=
  (q%19683=13566 ∧ 41≤J) ∨
    (1≤T ∧ ((q%2187=976 ∧ 37≤J) ∨ (q%19683∈extra ∧ 42≤J)))

def earlyFive (q T J : ℕ) := q%59049=53464 ∧ 1≤T ∧ 42≤J

theorem necessary (time : T≤1) (cap : J≤45) (yes : AnyHit (origin q) T J) :
    earlyAny q T J := by
  by_cases zero : T=0
  · subst T
    have a := places_plain (h:=44) (mt clean.mp (not_not.mpr (yes.extend le_rfl cap))) 9
    rw [plain0] at a
    have tag : q%19683=13566 := List.mem_singleton.mp a
    refine .inl ⟨tag,?_⟩
    by_contra! low
    have no := places_plain (h:=39) (mt clean.mp (not_not.mpr (yes.extend le_rfl (by omega)))) 0
    rw [plain0_short] at no
    contradiction
  have cost : 37≤J := by
    by_contra! low
    have no := places_plain (h:=35) (mt clean.mp (not_not.mpr (yes.extend time (by omega)))) 0
    rw [plain36] at no
    contradiction
  by_cases first : J≤40
  · have a := places_plain (h:=39) (mt clean.mp (not_not.mpr (yes.extend time first))) 7
    rw [plain40] at a
    exact .inr ⟨by omega,.inl ⟨List.mem_singleton.mp a,cost⟩⟩
  have low : q%19683%2187=q%2187 := Nat.mod_mod_of_dvd _ (by decide)
  by_cases next : J≤41
  · have a := places_plain (h:=40) (mt clean.mp (not_not.mpr (yes.extend time next))) 9
    rw [plain41] at a
    rw [show (3:ℕ)^9=19683 by decide] at a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    unfold earlyAny
    omega
  have a := places_plain (h:=44) (mt clean.mp (not_not.mpr (yes.extend time cap))) 9
  rw [plain45] at a
  rw [show (3:ℕ)^9=19683 by decide] at a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  simp only [earlyAny,extra,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem necessary_five (time : T≤1) (cap : J≤43) (yes : FiveHit (origin q) T J) :
    earlyFive q T J := by
  have a := places_marked (h:=39) (mt marked_clean.mp (not_not.mpr (yes.extend time cap))) 10
  rw [marked43] at a
  refine ⟨List.mem_singleton.mp a,?_,?_⟩
  · by_contra! low
    have no := places_marked (h:=41) (T:=0)
      (mt marked_clean.mp (not_not.mpr (yes.extend (by omega) (by omega)))) 0
    rw [marked0] at no;contradiction
  by_contra! low
  have no := places_marked (h:=37) (mt marked_clean.mp (not_not.mpr (yes.extend time (by omega)))) 0
  rw [marked41] at no;contradiction

end CollatzMarks.FirstCheckpoint
