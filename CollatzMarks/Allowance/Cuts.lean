import CollatzMarks.Allowance.High
import CollatzMarks.First158.Verdict

/-! Reuse the two verified terminal bounds. Only the long,
unbounded part requires the new projection estimate. -/
namespace CollatzMarks.Allowance
open Thin ClockGap First158
open private count_le from CollatzMarks.Window
variable {p t v i a q d s x y c j m : ℕ}

def power (s : ℕ) := if s = 78 then 78 else 81

theorem terminal (side : s=78 ∨ s=80) (unit : x%3 ≠ 0)
    (hit : (shortcut^[s]) x = y) (split : odds s x = j)
    (div : 3^159 ∣ 2^s*y+1) (reach : 3^j*(x+c) = 2^s*y+1) :
    8^j*price c ≤ 4^power s := by
  have low : odds s x ≤ s := count_le ..
  have dv : 3^(odds s x+1) ∣ 2^s*((shortcut^[s]) x)+1 := by
    rw [hit]
    exact (pow_dvd_pow _ (by clear * - side low; omega)).trans div
  have cover : Covers x s s 1 (4^power s) := by
    rcases side with rfl|rfl
    · exact holds unit le_rfl dv
    exact cost80 unit le_rfl dv
  have bound := cover.2 rfl c
  rw [hit,split] at bound
  exact bound reach

set_option exponentiation.threshold 600 in
theorem lower_length (pos : 5 ≤ a)
    (cost : 2^(3*158)*price a ≤ 2^(2*v+2*power s)) :
    158 ≤ v ∧ 2^(3*158)*price a ≤ 2^(2*v+162) := by
  have hi : power s ≤ 81 := by unfold power; split <;> omega
  have total := cost.trans (Nat.pow_le_pow_right (by decide) (show 2*v+2*power s ≤ 2*v+162 by omega))
  have lo : 2^4 ≤ price a := (Nat.mul_le_mul (by omega : 4 ≤ a) (by omega : 4 ≤ a)).trans (at_least a)
  have floor := (Nat.mul_le_mul_left (2^(3*158)) lo).trans total
  rw [←pow_add] at floor
  have := ordered floor
  exact ⟨by omega,total⟩

theorem roster (side : s=78 ∨ s=80) (state : mirror v a=(158-j,c))
    (reach : 3^j*(x+c) = 2^s*y+1) (split : odds s x = j) (live : 2 ≤ c)
    (small : c < 2^s) (pos : 5 ≤ a) (odd : a%2=1) (free : a%3 ≠ 0)
    (cost : 2^(3*158)*price a ≤ 2^(2*v+2*power s)) (stop : v ≤ 162) :
    (a=7 ∧ v=161) ∨ (a=13 ∧ v=162) := by
  have bound : j ≤ s := split ▸ (show odds s x ≤ s from count_le ..)
  rcases side with rfl|rfl
  · obtain ⟨lo,hi,sz⟩ := (size (by omega : 2 ≤ a)
      (by omega : v+78 ≤ 158+85) cost).2 rfl le_rfl
    exact False.elim (no_small state reach split live small bound lo hi sz)
  obtain ⟨lo,hi,sz⟩ := (range80 pos (by omega : v+80 ≤ 158+87) cost).2 rfl le_rfl
  have which := four_cases state reach split live small bound lo hi sz odd free
  clear * - which stop
  unfold chosen at which
  omega

end CollatzMarks.Allowance
