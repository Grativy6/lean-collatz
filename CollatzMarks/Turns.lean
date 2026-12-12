import CollatzMarks.Cycle

/-! Charging the additive correction only at transitions from an even to
an odd state. Those are exactly the local minima of the shortcut orbit. -/

namespace CollatzMarks.Cycle
open Thin Finset
open private odds_next from CollatzMarks.Thin

def minima (n p : ℕ) :=
  ((Finset.range p).filter fun i =>
    (shortcut^[i+1]) n < (shortcut^[i]) n ∧
    (shortcut^[i+1]) n < (shortcut^[i+2]) n).card

private def tick (x : ℕ) :=
  if shortcut x < x ∧ shortcut x < shortcut (shortcut x) then 1 else 0

private theorem minima_next (n t : ℕ) :
    minima n (t+1) = minima n t + tick ((shortcut^[t]) n) := by
  rw [minima,Finset.card_filter,Finset.sum_range_succ,minima,Finset.card_filter]
  rw [show t+2=t+1+1 by rfl,Function.iterate_succ_apply' shortcut (t+1),
    Function.iterate_succ_apply' shortcut t]
  rfl

/-- Only odd states use the shifted coordinate. Consecutive odd steps
therefore multiply it by 3/2 without a new additive charge. -/
private def liftState (x : ℕ) := x+oddUpdate x

private theorem step_bound {F x : ℕ} (hi : F<shortcut x) :
    2*F^(tick x)*liftState (shortcut x) ≤ 3^(oddUpdate x)*(F+1)^(tick x)*liftState x := by
  by_cases easy : 2*liftState (shortcut x) ≤ 3^(oddUpdate x)*liftState x
  · calc
      _ = F^(tick x)*(2*liftState (shortcut x)) := by ring
      _ ≤ (F+1)^(tick x)*(3^(oddUpdate x)*liftState x) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) easy
      _ = _ := by ring
  have even : x%2=0 := by
    by_contra odd
    simp [liftState,oddUpdate,shortcut,odd] at easy
    split at easy <;> omega
  have h : shortcut x=x/2 := by simp [shortcut,even]
  have odd : (shortcut x)%2≠0 := by
    intro e
    simp [liftState,oddUpdate,even,e] at easy
    omega
  have turn : tick x=1 := by
    have h1 : shortcut x<x := by omega
    have h2 : shortcut x<shortcut (shortcut x) := by
      conv_rhs => rw [shortcut,if_neg odd]
      omega
    simp [tick,h1,h2]
  have hx : x=2*shortcut x := by omega
  rw [turn,pow_one,pow_one,liftState,liftState]
  rw [show oddUpdate x=0 by simp [oddUpdate,even],
    show oddUpdate (shortcut x)=1 by simp [oddUpdate,odd],pow_zero,one_mul,Nat.add_zero]
  conv_rhs => rw [hx]
  calc
    2*F*(shortcut x+1) = F*(2*shortcut x)+2*F := by ring
    _ ≤ F*(2*shortcut x)+2*shortcut x := Nat.add_le_add_left (Nat.mul_le_mul_left _ hi.le) _
    _ = (F+1)*(2*shortcut x) := by ring

private theorem charged {F n : ℕ} (high : ∀ i, F < (shortcut^[i]) n) (t : ℕ) :
    2^t*F^(minima n t)*liftState ((shortcut^[t]) n) ≤
      3^(odds t n)*(F+1)^(minima n t)*liftState n := by
  induction t with
  | zero => rw [minima,Finset.card_filter];simp [odds,shortcutProfile]
  | succ t ih =>
    let x := (shortcut^[t]) n
    have price : F < shortcut x := by simpa [x,Function.iterate_succ_apply'] using high (t+1)
    rw [minima_next,odds_next,Function.iterate_succ_apply',pow_succ,pow_add,pow_add,pow_add]
    calc
      _ = (2^t*F^(minima n t))*(2*F^(tick x)*liftState (shortcut x)) := by dsimp [x];ring
      _ ≤ (2^t*F^(minima n t))*(3^(oddUpdate x)*(F+1)^(tick x)*liftState x) :=
        Nat.mul_le_mul_left _ (step_bound price)
      _ = 3^(oddUpdate x)*(F+1)^(tick x)*(2^t*F^(minima n t)*liftState x) := by ring
      _ ≤ 3^(oddUpdate x)*(F+1)^(tick x)*(3^(odds t n)*(F+1)^(minima n t)*liftState n) :=
        Nat.mul_le_mul_left _ ih
      _ = _ := by dsimp [x];ring

/-- The number of minima controls the entire correction to 3^s/2^p. -/
theorem price_of_minima {n p F : ℕ} (hn : 2<n) (hp : 0<p)
    (cycle : (shortcut^[p]) n=n) (floor : Floor F) :
    2^p*F^(minima n p) ≤ 3^(odds p n)*(F+1)^(minima n p) := by
  have h := charged (above floor (by omega) (never_one hn hp cycle)) p
  rw [cycle] at h
  exact Nat.le_of_mul_le_mul_right h (by unfold liftState;omega)

open PowerCheck

/-- Both rounded-up bounds must fit simultaneously below one. -/
def tooFew (p s F m : ℕ) : Bool :=
  let t := track 3 1 (digits s p)
  let u := track (F+1) F (digits m 0)
  t.q==s && t.p==p && u.q==m && u.p==0 && decide (t.hi*u.hi<scale^2)

theorem test_minima {p s F m : ℕ} (hf : 0<F) (test : tooFew p s F m=true) :
    3^s*(F+1)^m < 2^p*F^m := by
  let t := track 3 1 (digits s p)
  let u := track (F+1) F (digits m 0)
  have checks : t.q=s ∧ t.p=p ∧ u.q=m ∧ u.p=0 ∧ t.hi*u.hi<scale^2 := by
    simpa only [tooFew,t,u,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] using test
  obtain ⟨tq,tp,uq,up,small⟩ := checks
  have ht : scale*3^t.q ≤ t.hi*(2^t.p*1^t.q) := (track_sound (a:=3) (by decide) (digits s p)).2
  have hu : scale*(F+1)^u.q ≤ u.hi*(2^u.p*F^u.q) :=
    (track_sound (a:=F+1) hf (digits m 0)).2
  rw [tq,tp,one_pow,Nat.mul_one] at ht
  rw [uq,up,pow_zero,one_mul] at hu
  apply Nat.lt_of_mul_lt_mul_left (a:=scale^2)
  calc
    _ = (scale*3^s)*(scale*(F+1)^m) := by ring
    _ ≤ (t.hi*2^p)*(u.hi*F^m) := Nat.mul_le_mul ht hu
    _ = t.hi*u.hi*(2^p*F^m) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right small (Nat.mul_pos (Nat.two_pow_pos p) (Nat.pow_pos hf))

theorem minima_lower {n p F m : ℕ} (hn : 2<n) (hp : 0<p)
    (cycle : (shortcut^[p]) n=n) (floor : Floor F) (hf : 0<F)
    (test : tooFew p (odds p n) F m=true) : m<minima n p := by
  by_contra! small
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le small
  have h := test_minima hf test
  rw [ha,pow_add,pow_add] at h
  rw [←Nat.mul_assoc,←Nat.mul_assoc] at h
  exact h.not_ge (Nat.mul_le_mul (price_of_minima hn hp cycle floor)
    (Nat.pow_le_pow_left (Nat.le_succ _) a))

/-- With the finite 71-bit input, a period below the reference
threshold must have this one pair of counts and many local minima. -/
theorem sole_exception (floor : Floor (2^71)) {n p : ℕ} (hn : 2<n) (hp : 0<p)
    (cycle : (shortcut^[p]) n=n) (short : p<217976794617) :
    p=114208327604 ∧ odds p n=72057431991 ∧ 13012221340 ≤ minima n p := by
  obtain ⟨pe,se⟩ := exceptional_pair floor hn hp cycle short
  refine ⟨pe,se,?_⟩
  have too : tooFew p (odds p n) (2^71) 13012221339=true := by
    rw [se,pe]
    decide +kernel
  exact minima_lower hn hp cycle floor (by decide) too

theorem period_if_few_minima (floor : Floor (2^71)) {n p : ℕ} (hn : 2<n) (hp : 0<p)
    (cycle : (shortcut^[p]) n=n) (few : minima n p < 13012221340) :
    217976794617 ≤ p := by
  by_contra! small
  exact few.not_ge (sole_exception floor hn hp cycle small).2.2

end CollatzMarks.Cycle
