import CollatzMarks.LocalFloor.Census

/-! Counts and two explicit handoffs. The clocks are ordinary
Collatz steps on both sides. These are meeting times, with
no claim of first contact. -/
namespace LocalFloorClient
open CollatzMarks CollatzMarks.LocalFloor

example : live.card=44070 := count
example : (grid 352).card=retained352 := census
example : 4*(grid 352).card<size 352 := by
  rw [previous_count,census];decide +kernel

example (j : ℕ) : Return (680153+4478976*j) := by
  apply smaller
  rw [rows_removed,Nat.add_mul_mod_self_left]
  decide

theorem first_pair (q : ℕ) :
    let n := 1008005801 + 1146617856*q
    let p := 908229593 + 1033121304*q
    let x := 1021758293 + 1162261467*q
    p<n ∧ p%12=5 ∧ (collatzStep^[31]) n=x ∧ (collatzStep^[5]) p=x := by
  have big := ordinary_profile 19 (2187*q) 1008005801
  have small := ordinary_profile 3 (129140163*q) 908229593
  rw [show shortcutProfile 19 1008005801=(12,1021758293) by decide +kernel] at big
  rw [show shortcutProfile 3 908229593=(2,1021758293) by decide +kernel] at small
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [show 1008005801+1146617856*q=2^19*(2187*q)+1008005801 by ring]
    exact big.trans (by dsimp;ring)
  rw [show 908229593+1033121304*q=2^3*(129140163*q)+908229593 by ring]
  exact small.trans (by dsimp;ring)

theorem later_pair (q : ℕ) :
    let n := 613855913 + 1174136684544*q
    let p := 65625917 + 125524238436*q
    let x := 49219438 + 94143178827*q
    p<n ∧ p%12=5 ∧ (collatzStep^[45]) n=x ∧ (collatzStep^[3]) p=x := by
  have big := ordinary_profile 29 (2187*q) 613855913
  have small := ordinary_profile 2 (31381059609*q) 65625917
  rw [show shortcutProfile 29 613855913=(16,49219438) by decide +kernel] at big
  rw [show shortcutProfile 2 65625917=(1,49219438) by decide +kernel] at small
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [show 613855913+1174136684544*q=2^29*(2187*q)+613855913 by ring]
    exact big.trans (by dsimp;ring)
  rw [show 65625917+125524238436*q=2^2*(31381059609*q)+65625917 by ring]
  exact small.trans (by dsimp;ring)

#print axioms first_pair
#print axioms later_pair
#print axioms CollatzMarks.LocalFloor.target
#print axioms CollatzMarks.LocalFloor.census
end LocalFloorClient
