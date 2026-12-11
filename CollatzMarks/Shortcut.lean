import CollatzMarks.Ancestry

/-! Exact transport of an entire arithmetic progression through ordinary
Collatz steps. A shortcut counts one halving and may also count an odd update. -/

namespace CollatzMarks

/-- An ordinary forward trajectory with no prescribed number of steps. -/
def Visits (x y : ℕ) : Prop := ∃ t : ℕ, (collatzStep^[t]) x = y

theorem Visits.trans {x y z : ℕ} (h : Visits x y) (g : Visits y z) : Visits x z := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := g
  exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj]⟩

/-- A shortcut advances one ordinary step at even states and two at odd states. -/
def shortcut (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def shortcutGain (x : ℕ) : ℕ := if x % 2 = 0 then 1 else 3

theorem visits_shortcut (x : ℕ) : Visits x (shortcut x) := by
  by_cases h : x % 2 = 0
  · exact ⟨1, by simp [shortcut, collatzStep, Nat.even_iff, h]⟩
  · have hnext : (3 * x + 1) % 2 = 0 := by omega
    refine ⟨2, ?_⟩
    change collatzStep (collatzStep x) = shortcut x
    simp [collatzStep, shortcut, Nat.even_iff, h, hnext]

/-- One shortcut step on a line of fixed parity. -/
theorem shortcut_affine (d q c : ℕ) :
    shortcut (2 * d * q + c) = shortcutGain c * d * q + shortcut c := by
  simp only [Nat.mul_assoc]
  generalize d * q = t
  have hm : (2 * t + c) % 2 = c % 2 := by omega
  by_cases hc : c % 2 = 0 <;> simp [shortcut, shortcutGain, hm, hc] <;> omega

/-- The number of additional ordinary updates in one shortcut. -/
def oddUpdate (x : ℕ) : ℕ := if x % 2 = 0 then 0 else 1

theorem ordinary_shortcut (x : ℕ) : (collatzStep^[1 + oddUpdate x]) x = shortcut x := by
  by_cases h : x % 2 = 0
  · simp [oddUpdate, shortcut, collatzStep, Nat.even_iff, h]
  · have hnext : (3 * x + 1) % 2 = 0 := by omega
    simp only [oddUpdate, if_neg h, Nat.reduceAdd]
    change collatzStep (collatzStep x) = shortcut x
    simp [collatzStep, shortcut, Nat.even_iff, h, hnext]

/-- Starting from the intercept, count the odd updates and retain the endpoint. -/
def shortcutProfile : ℕ → ℕ → ℕ × ℕ
  | 0, c => (0, c)
  | k + 1, c =>
    let p := shortcutProfile k (shortcut c)
    (p.1 + oddUpdate c, p.2)

/-- At depth `k`, one computation at `c` specifies the entire translated
trajectory's endpoint and its exact number of ordinary steps. -/
theorem ordinary_profile (k q c : ℕ) :
    (collatzStep^[k + (shortcutProfile k c).1]) (2^k * q + c) =
      3^(shortcutProfile k c).1 * q + (shortcutProfile k c).2 := by
  induction k generalizing q c with
  | zero => simp [shortcutProfile]
  | succ k ih =>
    let p := shortcutProfile k (shortcut c)
    have ho : oddUpdate (2 * 2^k * q + c) = oddUpdate c := by
      unfold oddUpdate
      rw [Nat.mul_assoc, show (2 * (2^k * q) + c) % 2 = c % 2 by omega]
    have hfirst : (collatzStep^[1 + oddUpdate c]) (2 * 2^k * q + c) = shortcut (2 * 2^k * q + c) := by
      rw [← ho]
      exact ordinary_shortcut _
    have hg : shortcutGain c = 3^(oddUpdate c) := by
      by_cases hc : c % 2 = 0 <;> simp [shortcutGain, oddUpdate, hc]
    change (collatzStep^[k + 1 + (p.1 + oddUpdate c)]) (2^(k+1) * q + c) =
      3^(p.1 + oddUpdate c) * q + p.2
    rw [show k + 1 + (p.1 + oddUpdate c) = (k + p.1) + (1 + oddUpdate c) by omega,
      pow_succ' 2, Function.iterate_add_apply, hfirst, shortcut_affine]
    rw [show shortcutGain c * 2^k * q = 2^k * (shortcutGain c * q) by ring]
    rw [show (collatzStep^[k+p.1]) (2^k * (shortcutGain c * q) + shortcut c) =
      3^p.1 * (shortcutGain c * q) + p.2 from ih _ _]
    rw [hg, pow_add]
    ring

/-- Equal profiles give two entire families the same ordinary time and destination. -/
theorem meet_of_same_profile {k a b : ℕ} (h : shortcutProfile k a = shortcutProfile k b) (q : ℕ) :
    Meet (2^k * q + a) (2^k * q + b) := by
  exact ⟨_, _, (ordinary_profile k q a).trans (by rw [h]; exact (ordinary_profile k q b).symm)⟩

/-- Two starts twelve apart take different marked routes and meet after
exactly twelve ordinary steps at the displayed common value. -/
theorem parallel_twelve (q : ℕ) :
    (collatzStep^[12]) (321 + 512*q) = 17 + 27*q ∧
    (collatzStep^[12]) (309 + 512*q) = 17 + 27*q := by
  have ha : shortcutProfile 9 321 = (3,17) := by decide
  have hb : shortcutProfile 9 309 = (3,17) := by decide
  constructor
  · simpa only [ha, Nat.reducePow, Nat.reduceAdd, Nat.add_comm] using ordinary_profile 9 q 321
  · simpa only [hb, Nat.reducePow, Nat.reduceAdd, Nat.add_comm] using ordinary_profile 9 q 309

end CollatzMarks
