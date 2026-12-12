import CollatzMarks.BlockCover
import CollatzMarks.PowerCheck

/-! A returning path above a verified floor is constrained by two
power comparisons. The exponents are the shortcut period p and the
number s of odd updates. Neither period has to be minimal. -/

namespace CollatzMarks.Cycle
open Thin
open private odd_split from CollatzMarks.RisingPrice
open private to_short from CollatzMarks.RisingPrice
open private reachable from CollatzMarks.Thin
open private envelope from CollatzMarks.Window

def Floor (F : ℕ) := ∀ n, 0<n → n≤F → ReachesOne n

theorem repeated {n p : ℕ} (cycle : (shortcut^[p]) n=n) (r : ℕ) :
    (shortcut^[p*r]) n=n ∧ odds (p*r) n=odds p n*r := by
  induction r with
  | zero => simp [odds,shortcutProfile]
  | succ r ih =>
    rw [Nat.mul_succ,Function.iterate_add_apply,cycle,ih.1,Nat.mul_succ]
    have h := odd_split p (p*r) n
    rw [cycle] at h
    exact ⟨rfl,h.trans (by rw [Nat.add_comm]; exact congrArg (· + odds p n) ih.2)⟩

theorem never_one {n p : ℕ} (hn : 2<n) (hp : 0<p) (cycle : (shortcut^[p]) n=n) :
    ¬ReachesOne n := by
  rintro ⟨t,hit⟩
  obtain ⟨j,hj,_⟩ := to_short (by decide : 1%2=1) hit
  have loop (k : ℕ) : (shortcut^[k]) 1=1 ∨ (shortcut^[k]) 1=2 := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h|h <;> rw [h] <;> decide
  have ret := (repeated cycle j).1
  rw [show p*j=p*j-j+j by have := Nat.le_mul_of_pos_left j hp; omega,
    Function.iterate_add_apply,hj] at ret
  have := loop (p*j-j)
  omega

theorem above {F n : ℕ} (floor : Floor F) (pos : 0<n) (bad : ¬ ReachesOne n)
    (i : ℕ) : F < (shortcut^[i]) n := by
  have hx : 0 < (shortcut^[i]) n := by
    induction i with
    | zero => exact pos
    | succ i ih =>
      rw [Function.iterate_succ_apply',shortcut]
      split <;> omega
  by_contra! le
  obtain ⟨j,hj⟩ := reachable n i
  obtain ⟨k,hk⟩ := floor _ hx le
  exact bad ⟨k+j,by rw [Function.iterate_add_apply,hj,hk]⟩

/-- Parity makes the lower power comparison strict at every positive period. -/
theorem lower {n p : ℕ} (hp : 0<p) (cycle : (shortcut^[p]) n=n) :
    3^(odds p n) < 2^p := by
  have h := (envelope p n).1
  rw [cycle] at h
  have le := Nat.le_of_mul_le_mul_right h (Nat.succ_pos n)
  have three : 3^(odds p n)%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  have two : 2 ∣ 2^p := dvd_pow_self _ hp.ne'
  unfold odds at *
  omega

/-- Repeat the whole cycle to eliminate the cost of a partial last block. -/
theorem upper {F A B M p n : ℕ} (scale : 3*B≤A) (hb : 0<B) (pass : Blocks.Pass F A B M)
    (pos : 0<n) (high : ∀ i, F < (shortcut^[i]) n) (cycle : (shortcut^[p]) n=n) :
    2^p*B^(odds p n) ≤ A^(odds p n) := by
  have ha : 0<A := by omega
  apply Blocks.remove_slack (C:=4^M) (Nat.pow_pos ha)
  intro r
  obtain ⟨land,count⟩ := repeated cycle r
  have h := Blocks.envelope scale pass high (p*r)
  rw [land,count,pow_mul,pow_mul,pow_mul,←mul_pow] at h
  exact Nat.le_of_mul_le_mul_right h pos

/-- A Farey interval with determinant one. The integer gaps on each
side are positive, so the numerator and denominator dominate the
corresponding mediant entries. -/
theorem between {a b c d p s : ℕ} (det : b*c=a*d+1)
    (low : a*s < b*p) (high : d*p < c*s) :
    a+c ≤ p ∧ b+d ≤ s := by
  have ep : c*(b*p)+a*(c*s) = p+(c*(a*s)+a*(d*p)) := by
    calc
      _ = (b*c)*p+a*(c*s) := by ring
      _ = _ := by rw [det];ring
  have es : d*(b*p)+b*(c*s) = s+(d*(a*s)+b*(d*p)) := by
    calc
      _ = d*(b*p)+(b*c)*s := by ring
      _ = _ := by rw [det];ring
  have lines (u v : ℕ) : u*(a*s)+v*(d*p)+(u+v) ≤ u*(b*p)+v*(c*s) := by
    calc
      _ = u*(a*s+1)+v*(d*p+1) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ low) (Nat.mul_le_mul_left _ high)
  have := lines c a
  have := lines d b
  omega

theorem ratio_upper {p s A B d c : ℕ} (hb : 0<B) (sp : 0<s)
    (high : 2^p*B^s ≤ A^s) (right : PowerCheck.test A B d c false=true) :
    d*p < c*s := by
  have rt := PowerCheck.upper hb right
  have r : 2^(d*p)*B^(s*d) < 2^(c*s)*B^(s*d) := calc
    _ = (2^p*B^s)^d := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm p d]
    _ ≤ (A^s)^d := Nat.pow_le_pow_left high _
    _ = (A^d)^s := by rw [←pow_mul,Nat.mul_comm s d,pow_mul]
    _ < (2^c*B^d)^s := Nat.pow_lt_pow_left rt sp.ne'
    _ = _ := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm d s]
  have t := Nat.lt_of_mul_lt_mul_right r
  exact lt_of_not_ge (fun bad => t.not_ge (Nat.pow_le_pow_right (by decide) bad))

/-- Compare against checked rational endpoints without constructing
a numeral with billions of digits or introducing logarithms. -/
theorem ratio_interval {a b c d p s A B : ℕ}
    (hb : 0<B) (sp : 0<s)
    (low : 3^s < 2^p) (high : 2^p*B^s ≤ A^s)
    (left : PowerCheck.test 3 1 b a true = true)
    (right : PowerCheck.test A B d c false = true) :
    a*s < b*p ∧ d*p < c*s := by
  have lt : 2^a < 3^b := by
    simpa only [one_pow,Nat.mul_one] using PowerCheck.lower (by decide : 0<1) left
  have l : 2^(a*s) < 2^(b*p) := calc
    _ = (2^a)^s := pow_mul _ _ _
    _ < (3^b)^s := Nat.pow_lt_pow_left lt sp.ne'
    _ = (3^s)^b := by rw [←pow_mul,Nat.mul_comm b s,pow_mul]
    _ ≤ (2^p)^b := Nat.pow_le_pow_left low.le _
    _ = _ := by rw [←pow_mul,Nat.mul_comm p b]
  exact ⟨lt_of_not_ge (fun bad => l.not_ge (Nat.pow_le_pow_right (by decide) bad)),
    ratio_upper hb sp high right⟩

theorem period_pair {a b c d p s A B : ℕ}
    (det : b*c=a*d+1) (hb : 0<B) (sp : 0<s)
    (low : 3^s < 2^p) (high : 2^p*B^s ≤ A^s)
    (left : PowerCheck.test 3 1 b a true = true)
    (right : PowerCheck.test A B d c false = true) :
    a+c ≤ p ∧ b+d ≤ s := by
  obtain ⟨h₁,h₂⟩ := ratio_interval hb sp low high left right
  exact between det h₁ h₂

/-- Reusable transfer from an explicit floor, an affine covering tree
and two certified comparisons to ordinary integer bounds. -/
theorem from_cover {a b c d F A B M n p : ℕ} (hn : 2<n) (hp : 0<p)
    (cycle : (shortcut^[p]) n=n) (floor : Floor F)
    (scale : 3*B ≤ A) (hb : 0<B) (pass : Blocks.Pass F A B M)
    (det : b*c=a*d+1)
    (left : PowerCheck.test 3 1 b a true = true)
    (right : PowerCheck.test A B d c false = true) :
    a+c ≤ p ∧ b+d ≤ odds p n := by
  have pos : 0<n := by omega
  have high := above floor pos (never_one hn hp cycle)
  have bound := upper scale hb pass pos high cycle
  have sp : 0<odds p n := by
    by_contra! fail
    rw [show odds p n=0 by omega,pow_zero,pow_zero,Nat.mul_one] at bound
    exact (Nat.pow_lt_pow_right (by decide : 1<2) hp).not_ge (by simpa using bound)
  exact period_pair det hb sp (lower hp cycle) bound left right

theorem checked_floor : Floor 4478976 := reaches_one_through_period

/-- Uses only the project's own kernel-checked interval. -/
theorem minimum_period {p n : ℕ} (hn : 2<n) (hp : 0<p) (cycle : (shortcut^[p]) n=n) :
    15241 ≤ p ∧ 9616 ≤ odds p n := by
  exact from_cover (a:=1054) (b:=665) (c:=14187) (d:=8951) hn hp cycle checked_floor
    (by decide) (by decide) Blocks.short_pass (by decide) (by decide +kernel) (by decide +kernel)

/-- The finite range through 2^71 is a premise of this comparison. -/
theorem period_if_71 (floor : Floor (2^71)) {p n : ℕ}
    (hn : 2<n) (hp : 0<p) (cycle : (shortcut^[p]) n=n) :
    114208327604 ≤ p ∧ 72057431991 ≤ odds p n := by
  exact from_cover (a:=103768467013) (b:=65470613321) (c:=10439860591) (d:=6586818670)
    (M:=1) (A:=3*2^71+1) (B:=2^71) hn hp cycle floor (by decide) (by decide)
    (by unfold Blocks.Pass;decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- A sufficient larger floor for the reference period bound. -/
theorem period_if_72 (floor : Floor (2^72)) {p n : ℕ}
    (hn : 2<n) (hp : 0<p) (cycle : (shortcut^[p]) n=n) :
    217976794617 ≤ p ∧ 137528045312 ≤ odds p n := by
  exact from_cover (a:=103768467013) (b:=65470613321) (c:=114208327604) (d:=72057431991)
    (M:=1) (A:=3*2^72+1) (B:=2^72) hn hp cycle floor (by decide) (by decide)
    (by unfold Blocks.Pass;decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

/-- A second sufficient input. The missing cover appears visibly,
separate from the verified finite-floor hypothesis. -/
theorem period_if_cover_71 (floor : Floor (2^71)) {M : ℕ}
    (cover : Blocks.Pass (2^71) (3*(50*2^71)+27) (50*2^71) M)
    {p n : ℕ} (hn : 2<n) (hp : 0<p) (cycle : (shortcut^[p]) n=n) :
    217976794617 ≤ p ∧ 137528045312 ≤ odds p n := by
  exact from_cover (a:=103768467013) (b:=65470613321) (c:=114208327604) (d:=72057431991)
    hn hp cycle floor (by decide) (by decide) cover (by decide) (by decide +kernel) (by decide +kernel)

private theorem unique_small {s p : ℕ} (hp : 0<p) (short : p<217976794617)
    (lo : 103768467013*s<65470613321*p) (hi : 78644250661*p<124648188195*s) :
    p=114208327604 ∧ s=72057431991 := by
  by_cases low : 72057431991*p < 114208327604*s
  · have contradiction := (between (by decide) lo low).1
    exact False.elim (short.not_ge contradiction)
  by_cases large : 114208327604*s < 72057431991*p
  · have contradiction := (between (by decide) large hi).1
    exact False.elim (short.not_ge (le_trans (by decide) contradiction))
  have eq : 72057431991*p = 114208327604*s := le_antisymm (le_of_not_gt large) (le_of_not_gt low)
  have divides : 114208327604 ∣ p :=
    (by decide +kernel : Nat.Coprime 114208327604 72057431991).dvd_of_dvd_mul_left ⟨s,eq⟩
  obtain ⟨m,hm⟩ := divides
  have one : m=1 := by
    by_cases h2 : 2≤m
    · have impossible := Nat.mul_le_mul_left 114208327604 h2
      rw [←hm] at impossible
      exact False.elim (short.not_ge (le_trans (by decide) impossible))
    have hn : m≠0 := by intro h;rw [h,Nat.mul_zero] at hm;exact hp.ne' hm
    exact Nat.le_antisymm (by exact le_of_not_gt h2) (Nat.pos_of_ne_zero hn)
  rw [one,Nat.mul_one] at hm
  refine ⟨hm,?_⟩
  rw [hm,Nat.mul_comm] at eq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<114208327604) eq.symm

/-- At the 71-bit floor only one pair fits below the reference period.
The outer fractions here have determinant two, with one reduced fraction
between them of sufficiently small numerator. -/
theorem exceptional_pair (floor : Floor (2^71)) {p n : ℕ}
    (hn : 2<n) (hp : 0<p) (cycle : (shortcut^[p]) n=n)
    (short : p < 217976794617) :
    p=114208327604 ∧ odds p n=72057431991 := by
  let s := odds p n
  have pos : 0<n := by omega
  have aboveF := above floor pos (never_one hn hp cycle)
  have high := upper (A:=3*2^71+1) (B:=2^71) (M:=1) (by decide) (by decide)
    (by unfold Blocks.Pass;decide +kernel) pos aboveF cycle
  have p0 := period_if_71 floor hn hp cycle
  have odd : 0<s := lt_of_lt_of_le (by decide) p0.2
  obtain ⟨lo,hi⟩ := ratio_interval (a:=103768467013) (b:=65470613321)
    (c:=124648188195) (d:=78644250661) (by decide : 0<2^71)
    odd (lower hp cycle) high (by decide +kernel) (by decide +kernel)
  exact unique_small hp short lo hi

end CollatzMarks.Cycle
