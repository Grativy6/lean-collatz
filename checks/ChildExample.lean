import CollatzMarks.Mixed.Observation
import CollatzMarks.Mixed.Tally

/-! One address from the full table, checked without running the census.
A hit means exclusion from the least-failure search. An open sibling
only lacks that exclusion. -/
namespace ChildExample
open CollatzMarks Mixed

def route : Rule := ⟨6,181,512,729,-89,19,28,false⟩

theorem high_hit : Rule.valid 19 7 1607 262171 route=true := by decide +kernel

theorem low_does_not_inherit : Rule.valid 19 7 1607 27 route=false := by decide +kernel

/-- If the given inputs described a least failure, the uncovered arm
of this rule would have to be the low one. -/
theorem remaining {k : ℕ} (bad : IntervalMap.Minimum k)
    (base : k%262144=27) (trit : k%729=181) : k%524288=27 := by
  have h := Split.lift (k:=k) (b:=18) (rs:=[27]) (by simp [base])
  change k%524288 ∈ [27,262171] at h
  rcases List.mem_cons.mp h with low|hi
  · exact low
  have value := List.mem_singleton.mp hi
  have valid : route.valid 19 7 1607 (k%2^19)=true := by
    change route.valid 19 7 1607 (k%524288)=true
    rw [value];exact high_hit
  have miss := Rule.misses (w:=route) (b:=19) (d:=7) (inv:=1607) bad valid
  have tag : route.accepts (k%3^7)=true := by
    change (k%2187%729==181)=true
    rw [Nat.mod_mod_of_dvd _ (by decide : 729∣2187),trit];rfl
  rw [tag] at miss
  contradiction

def start (q : ℕ) := 382205952*q+373030939
def smaller (q : ℕ) := 268435456*q+261991551
def contact (q : ℕ) := 1162261467*q+1134360902

theorem clocks (q : ℕ) :
    0<smaller q ∧ smaller q<start q ∧
    (collatzStep^[32]) (start q)=contact q ∧ (collatzStep^[47]) (smaller q)=contact q := by
  have a := ordinary_profile 19 (729*q) 373030939
  have b := ordinary_profile 28 q 261991551
  rw [show shortcutProfile 19 373030939=(13,1134360902) by decide +kernel] at a
  rw [show shortcutProfile 28 261991551=(19,1134360902) by decide +kernel] at b
  rw [←Nat.mul_assoc,←Nat.mul_assoc] at a
  exact ⟨by unfold smaller;omega,by unfold smaller start;omega,a,b⟩

theorem worked :
    (collatzStep^[32]) 755236891=2296622369 ∧
    (collatzStep^[47]) 530427007=2296622369 := (clocks 1).2.2

#print axioms clocks
#print axioms remaining
end ChildExample
