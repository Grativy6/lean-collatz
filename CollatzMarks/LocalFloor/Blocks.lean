import CollatzMarks.LocalFloor.Census
import CollatzMarks.Climbs.Twelve

/-! Compare the older clock proof at height 12 with the new prices.
The first ten shortcuts use nine odd moves. Each repeat then uses
exactly two in three shortcuts, gaining 52 units against the test. -/
namespace CollatzMarks.LocalFloor
open Thin Climbs
open private odds_next from CollatzMarks.Thin
open private profile_shift profile_end from CollatzMarks.Window
open private odd_split from CollatzMarks.RisingPrice
variable {k u q t i j n : ℕ}

theorem score_add (n i j : ℕ) :
    odds (i+j) n=odds i n+odds j ((shortcut^[i]) n) := by
  rw [Nat.add_comm]
  exact odd_split i j n

theorem step_lower (n : ℕ) (le : i≤j) : odds i n≤odds j n := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [score_add];omega

theorem root_start (t : ℕ) :
    odds 10 (Home.root t)=9 ∧ (shortcut^[10]) (Home.root t)=Home.exit t := by
  unfold odds
  rw [←profile_end,show Home.root t=2^10*(4374*t)+236201 by unfold Home.root;ring,
    profile_shift,show shortcutProfile 10 236201=(9,4540211) by decide +kernel]
  unfold Home.exit
  exact ⟨rfl,by dsimp;ring⟩

private theorem contract (src : n+5=2^(3*k)*u) :
    odds (3*k) n=2*k ∧ (shortcut^[3*k]) n+5=3^(2*k)*u := by
  induction k generalizing n u with
  | zero => simp [odds,shortcutProfile];simpa using src
  | succ k ih =>
    let z := 2^(3*k)*u
    have eq : n+5=8*z := by rw [src,Nat.mul_succ,pow_add];unfold z;ring
    have h : shortcutProfile 3 n=(2,9*z-5) := by
      rw [show n=2^3*(z-1)+3 by omega,profile_shift, show shortcutProfile 3 3=(2,4) by decide]
      exact Prod.ext rfl (by dsimp;omega)
    have h1 : (shortcut^[3]) n=9*z-5 := by rw [←profile_end,h]
    have h2 : odds 3 n=2 := by unfold odds;rw [h]
    have more := ih (n:=9*z-5) (u:=9*u) (by
      rw [show 2^(3*k)*(9*u)=9*z by unfold z;ring];omega)
    rw [Nat.mul_succ,Nat.add_comm (3*k) 3,score_add,h1,h2,more.1,
      Nat.add_comm 3,Function.iterate_add_apply,h1,more.2,Nat.mul_succ,pow_add]
    constructor <;> ring

theorem block_at (src : Home.exit t+5=2^(3*k)*u) :
    odds (10+3*k) (Home.root t)=9+2*k ∧
      (shortcut^[10+3*k]) (Home.root t)+5=3^(2*k)*u := by
  obtain ⟨a,b⟩ := root_start t
  rw [score_add,a,b,Nat.add_comm 10,Function.iterate_add_apply,b]
  exact ⟨by rw [(contract src).1],(contract src).2⟩

theorem early (src : Home.exit t+5=2^(3*k)*u) (small : 11+j≤10+3*k) :
    bar j (digit (11+j) (Home.root t)) ≤ odds (11+j) (Home.root t) := by
  let i := (j+1)/3
  have le : i≤k := by unfold i;omega
  have eq : Home.exit t+5=2^(3*i)*(2^(3*k-3*i)*u) := by
    rw [src,←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le (by omega)]
  have h := (block_at eq).1
  have inc := step_lower (Home.root t) (show 10+3*i≤11+j by unfold i;omega)
  have hi : ∀ r, extra r≤1097 := by intro r;unfold extra;split <;> decide
  have := hi (digit (11+j) (Home.root t))
  unfold bar
  unfold i at h inc
  omega

end CollatzMarks.LocalFloor
