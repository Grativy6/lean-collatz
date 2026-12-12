import CollatzMarks.Cycle

/-! After the last nonzero input bit, the carry continues to evolve.
A complete future parity window is the binary residue of the current state
in a different encoding. Its required length can be bounded explicitly. -/

namespace CollatzMarks.Carry

open Thin
open private profile_end count_le envelope from CollatzMarks.Window
open private shifted reachable from CollatzMarks.Thin

def value (a k d : ℕ) :=
  (shortcut^[11+d]) (start a (k%2^d))

/-- The part read so far and the remaining input have different jobs. -/
theorem split_input (a k d : ℕ) :
    (shortcut^[11+d]) (start a k) =
      value a k d + 3^(score a d k)*(2187*(k/2^d)) := by
  have h := shifted a d (k%2^d) (k/2^d)
  rw [Nat.mod_add_div,score_period] at h
  rw [← profile_end,h]
  exact Nat.add_comm _ _

theorem after_last {a k d : ℕ} (h : k < 2^d) :
    (shortcut^[11+d]) (start a k)=value a k d := by
  rw [value,Nat.mod_eq_of_lt h]

/-- Once the higher bits vanish, no uniform simplification of the carry
has been assumed. The exact transition remains the shortcut step. -/
theorem zero_transition {a k d : ℕ} (h : k<2^d) (t : ℕ) :
    value a k (d+t) = (shortcut^[t]) (value a k d) := by
  have h' := h.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (show d≤d+t by omega))
  rw [←after_last h',←after_last h,←Nat.add_assoc, Nat.add_comm (11+d),Function.iterate_add_apply]

def Same (L x y : ℕ) : Prop :=
  ∀ i < L, (shortcut^[i]) x % 2 = (shortcut^[i]) y % 2

private theorem same_succ (L x y : ℕ) :
    Same (L+1) x y ↔ x%2=y%2 ∧ Same L (shortcut x) (shortcut y) := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    intro i hi
    simpa only [Function.iterate_succ_apply] using h (i+1) (by omega)
  · rintro ⟨same,next⟩ i hi
    cases i with
    | zero => exact same
    | succ i =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
      exact next i (by omega)

private theorem twice (x : ℕ) : 2*shortcut x=3^(oddUpdate x)*x+oddUpdate x := by
  by_cases e : x%2=0 <;> simp [shortcut,oddUpdate,e] <;> omega

/-- Agreement on all L parity readings is exactly congruence modulo 2^L. -/
theorem same_iff (L x y : ℕ) : Same L x y ↔ x ≡ y [MOD 2^L] := by
  induction L generalizing x y with
  | zero => simp [Same,Nat.ModEq,Nat.mod_one]
  | succ L ih =>
    rw [same_succ,ih,pow_succ']
    constructor
    · rintro ⟨par,e⟩
      have ho : oddUpdate x=oddUpdate y := by simp [oddUpdate,par]
      have m := e.mul_left' 2
      rw [twice,twice,←ho] at m
      have cop : (2*2^L).Coprime (3^(oddUpdate x)) := by
        rw [← pow_succ']
        exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
      exact Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' _ m)
    · intro eq
      have par : x%2=y%2 := eq.of_dvd (dvd_mul_right _ _)
      have ho : oddUpdate x=oddUpdate y := by simp [oddUpdate,par]
      refine ⟨par,Nat.ModEq.mul_left_cancel' (by decide : 2≠0) ?_⟩
      rw [twice,twice,←ho]
      exact (eq.mul_left _).add_right _

/-- A finite observation suffices for equality once it exceeds both
state widths. The upper bounds are part of the certificate. -/
theorem recover {x y L : ℕ} (hx : x<2^L) (hy : y<2^L) (same : Same L x y) : x=y :=
  ((same_iff _ _ _).mp same).eq_of_lt_of_lt hx hy

private theorem height (n t : ℕ) : 2^t*((shortcut^[t]) n+1) ≤ 3^t*(n+1) := by
  have h := (envelope t n).2
  have k := Nat.pow_le_pow_right (by decide : 0<3) (count_le t n)
  exact h.trans (by rw [Nat.mul_succ]; exact Nat.add_le_add_right (Nat.mul_le_mul_right n k) _)

/-- First J+1 states all fit in b+e bits. -/
theorem fits {J e n b : ℕ} (rate : 3^J ≤ 2^(J+e)) (size : n<2^b)
    {i : ℕ} (early : i ≤ J) : (shortcut^[i]) n < 2^(b+e) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le early
  have localRate : 3^i ≤ 2^(i+e) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos s)
    calc
      _ ≤ 3^i*3^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) s)
      _ = 3^(i+s) := (pow_add _ _ _).symm
      _ ≤ _ := rate
      _ = _ := by rw [show i+s+e=i+e+s by omega,pow_add 2 (i+e)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos i)
  calc
    _ ≤ 3^i*(n+1) := height n i
    _ ≤ 2^(i+e)*2^b := Nat.mul_le_mul localRate size
    _ = _ := by rw [pow_add,pow_add];ring

private theorem from_test {a p q : ℕ} (h : PowerCheck.test a 1 q p false=true) :
    a^q ≤ 2^p := by
  have e := PowerCheck.upper (by decide) h
  rw [one_pow,Nat.mul_one] at e
  exact e.le

private theorem rate : (3:ℕ)^15240 ≤ 2^(15240+8915) :=
  from_test (by decide +kernel)


/-- A recurring block on the same *integer* orbit either comes from
different carries, or spans at least the certified period. -/
theorem separated {n i j L : ℕ} (hn : 0<n) (bad : ¬ReachesOne n)
    (lt : i<j) (x : (shortcut^[i]) n<2^L) (y : (shortcut^[j]) n<2^L)
    (same : Same L ((shortcut^[i]) n) ((shortcut^[j]) n)) : 15241 ≤ j-i := by
  have repeated : (shortcut^[j-i]) ((shortcut^[i]) n)=(shortcut^[i]) n := by
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel lt.le]
    exact (recover x y same).symm
  have size := Cycle.above Cycle.checked_floor hn bad i
  exact (Cycle.minimum_period (by omega) (by omega) repeated).1

/-- If the first 15,241 positions include a repeated block of this
width, the start converges. The width includes a bound on the input. -/
theorem repeat_finishes {n b i j : ℕ} (hn : 0<n) (size : n<2^b)
    (lt : i<j) (cap : j≤15240)
    (same : Same (b+8915) ((shortcut^[i]) n) ((shortcut^[j]) n)) : ReachesOne n := by
  by_contra bad
  have := separated hn bad lt (fits rate size (lt.le.trans cap)) (fits rate size cap) same
  omega

/-- No later access to an absolute clock, fresh input or auxiliary
storage is assumed in this finite decoder statement. -/
theorem label_bound {n b N : ℕ} (hn : 0<n) (size : n<2^b) (bad : ¬ReachesOne n)
    (send : Fin 15241 → Fin N) (read : Fin N → ℕ → ℕ)
    (correct : ∀ i : Fin 15241, ∀ r < b+8915,
      read (send i) r = (shortcut^[r+i.val]) n%2) : 15241 ≤ N := by
  have avoid (i j : Fin 15241) (eq : send i = send j) (lt : i.val<j.val) : False := by
    apply bad
    apply repeat_finishes hn size lt (by have := j.isLt;omega)
    intro r hr
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply,
      ←correct i r hr,←correct j r hr,eq]
  have inj : Function.Injective send := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with a|a|a
    · exact False.elim (avoid i j eq a)
    · exact Fin.ext a
    · exact False.elim (avoid j i eq.symm a)
  simpa using Fintype.card_le_of_injective send inj

def digit (k i : ℕ) := k / 2^i % 2

/-- Only the selected finite interval of predictions is required.
The state is taken before each new bit of k. The same step and output
functions are used at each position. -/
theorem fixed_input_bound {a k d b N : ℕ}
    (hn : 0<start a k) (exhausted : k<2^d) (size : value a k d<2^b)
    (bad : ¬ReachesOne (start a k))
    (states : ℕ → Fin N) (step : Fin N → ℕ → Fin N) (out : Fin N → ℕ → ℕ)
    (run : ∀ t, states (t+1)=step (states t) (digit k t))
    (predicts : ∀ r < 15240+(b+8915),
      out (states (d+r)) (digit k (d+r)) =
        (shortcut^[r]) (value a k d)%2) : 15241 ≤ N := by
  have zero (r : ℕ) : digit k (d+r)=0 := by
    have lt := exhausted.trans_le (Nat.pow_le_pow_right (by decide : 0<2)
      (show d≤d+r by omega))
    rw [digit,Nat.div_eq_of_lt lt]
  have fromState (i r : ℕ) :
      (fun s => step s 0)^[r] (states (d+i)) = states (d+(r+i)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply',ih,
        show d+(r+1+i)=d+(r+i)+1 by omega,run,zero]
  have high := Cycle.above Cycle.checked_floor hn bad (11+d)
  have gone : ¬ReachesOne (value a k d) := by
    obtain ⟨t,e⟩ := reachable (start a k) (11+d)
    rw [after_last exhausted] at e
    intro done
    exact bad ((reachesOne_iterate_iff _ _).mp (e.symm ▸ done))
  rw [after_last exhausted] at high
  apply label_bound (by omega) size gone (fun i => states (d+i.val))
    (fun s r => out ((fun z => step z 0)^[r] s) 0)
  intro i r hr
  have correct := predicts (r+i.val) (by have := i.isLt;omega)
  rw [zero] at correct
  rw [fromState]
  exact correct

/-- At k=1, 65 and 133 further shortcuts after reading the last bit
produce different states with identical eleven-bit parity windows. -/
theorem one_more_bit :
    value 236201 1 1 = 67975240 ∧
    (shortcut^[65]) (value 236201 1 1)=3415 ∧
    (shortcut^[133]) (value 236201 1 1)=1367 ∧
    Same 11 3415 1367 ∧ ¬Same 12 3415 1367 ∧
    (shortcut^[11]) 3415=1217 ∧ (shortcut^[11]) 1367=488 := by
  rw [same_iff,same_iff]
  decide +kernel

end CollatzMarks.Carry
