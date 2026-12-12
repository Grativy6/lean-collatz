import CollatzMarks.Thin

/-! Counting states of *one* injective shortcut orbit by height
bounds its total rounding, uniformly in time. No score-survival hypothesis.
-/
namespace CollatzMarks.Sparse

open Finset Thin
open private odds_next from CollatzMarks.Thin
open private profile_shift profile_end intercept_lt envelope from CollatzMarks.Window

/-- The shortcut trajectory, with time as the argument. -/
abbrev walk (n t : ℕ) := (shortcut^[t]) n

/-- Raising the next binary bit toggles the last parity at depth d. -/
private theorem twins (d x : ℕ) :
    2^odds (d+1) x + 2^odds (d+1) (2^d+x) = 3*2^odds d x := by
  have h := profile_shift d 1 x
  rw [Nat.mul_one,Nat.mul_one] at h
  have count : odds d (2^d+x) = odds d x := by rw [odds,h];rfl
  have step : walk (2^d+x) d = 3^odds d x + walk x d := by
    rw [walk,←profile_end,h]
    exact congrArg (3^odds d x + ·) (profile_end d x)
  have odd : 3^odds d x % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
  rw [odds_next,odds_next d (2^d+x),count]
  change 2^(odds d x + oddUpdate (walk x d)) +
    2^(odds d x + oddUpdate (walk (2^d+x) d)) = _
  rw [step]
  unfold oddUpdate
  split_ifs <;> simp only [Nat.add_zero,pow_succ] <;> omega

theorem mass (d : ℕ) :
    ∑ x ∈ range (2^d), 2^odds d x = 3^d := by
  induction d with
  | zero => simp [odds,shortcutProfile]
  | succ d ih =>
    rw [pow_succ 2 d,Nat.mul_two,sum_range_add,←sum_add_distrib,pow_succ' 3 d,
      ←ih,mul_sum]
    exact sum_congr rfl (fun x _ => twins d x)

/-- A finite collection of values visited on one orbit. -/
def Along (n : ℕ) (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∃ i, walk n i = x

private theorem Along.subset {n : ℕ} {s t : Finset ℕ} (h : Along n s) (sub : t ⊆ s) :
    Along n t := fun x hx => h x (sub hx)

private theorem shift_inj {n : ℕ} (fr : Function.Injective (walk n))
    (d : ℕ) {s : Finset ℕ} (onPath : Along n s) : Set.InjOn (shortcut^[d]) ↑s := by
  intro x hx y hy e
  obtain ⟨i,rfl⟩ := onPath x hx
  obtain ⟨j,rfl⟩ := onPath y hy
  unfold walk at e
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply] at e
  exact congrArg (walk n) (Nat.add_left_cancel (fr e))

/-- After 13r steps, low-score values have distinct endpoints below 6561^r.
The other starting values are rare among the 8192^r possible residues. -/
theorem visits {n : ℕ} (fr : Function.Injective (walk n)) (r : ℕ)
    {s : Finset ℕ} (onPath : Along n s) (size : ∀ x ∈ s, x < 8192^r) :
    s.card ≤ 2*6561^r := by
  let good (x : ℕ) := odds (13*r) x ≤ 8*r
  let low := s.filter good
  let high := s.filter fun x => ¬good x
  have dy (x : ℕ) (hx : x∈s) : x < 2^(13*r) := by rw [pow_mul];exact size x hx
  have few : low.card ≤ 6561^r := by
    have maps : Set.MapsTo (shortcut^[13*r]) ↑low ↑(range (6561^r)) := by
      intro x hx
      obtain ⟨mem,score⟩ := mem_filter.mp hx
      have lt := intercept_lt (13*r) x (dy x mem)
      rw [profile_end] at lt
      apply mem_range.mpr
      refine lt.trans_le ?_
      rw [show (6561:ℕ)^r = 3^(8*r) by rw [pow_mul];rfl]
      exact Nat.pow_le_pow_right (by decide) score
    simpa only [card_range] using card_le_card_of_injOn _ maps
      (shift_inj fr _ (onPath.subset (filter_subset good s)))
  have rare : high.card ≤ 6561^r := by
    have sub : high ⊆ range (2^(13*r)) :=
      fun x hx => mem_range.mpr (dy x (mem_filter.mp hx).1)
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (8*r))
    calc
      _ = ∑ _x ∈ high, 2^(8*r) := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
      _ ≤ ∑ x ∈ high, 2^odds (13*r) x := by
        apply sum_le_sum
        intro x hx
        exact Nat.pow_le_pow_right (by decide) (lt_of_not_ge (mem_filter.mp hx).2).le
      _ ≤ ∑ x ∈ range (2^(13*r)), 2^odds (13*r) x :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
      _ = 3^(13*r) := mass _
      _ ≤ 2^(8*r)*6561^r := by
        rw [pow_mul,pow_mul,←mul_pow]
        exact Nat.pow_le_pow_left (by decide) _
  have sum : low.card+high.card=s.card := card_filter_add_card_filter_not good
  omega

/-- At positive x an odd shortcut multiplies its unrounded value by 1 + charge x.
An even shortcut needs no correction, so charging both is safe. -/
def charge (x : ℕ) : ℚ := 1 / (3*(x:ℚ))

private theorem charge_nonneg (x : ℕ) : 0 ≤ charge x := by
  unfold charge
  apply div_nonneg <;> positivity

private theorem band (r : ℕ) {s : Finset ℕ} (size : s.card ≤ 2*6561^(r+1))
    (lo : ∀ x ∈ s, 8192^r ≤ x) :
    ∑ x ∈ s, charge x ≤ 4374*(6561/8192:ℚ)^r := by
  have per (x : ℕ) (hx : x∈s) : charge x ≤ 1/(3*(8192:ℚ)^r) := by
    rw [charge,one_div,one_div]
    apply inv_anti₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast lo x hx) (by norm_num)
  have card : (s.card:ℚ) ≤ 2*(6561:ℚ)^(r+1) := by exact_mod_cast size
  calc
    _ ≤ _ := sum_le_card_nsmul _ _ _ per
    _ = s.card*(1/(3*(8192:ℚ)^r)) := by rw [nsmul_eq_mul]
    _ ≤ 2*6561^(r+1)*(1/(3*(8192:ℚ)^r)) := mul_le_mul_of_nonneg_right card (by apply div_nonneg <;> positivity)
    _ = _ := by rw [pow_succ,div_pow];ring

/-- A count on each height band suffices. This form also applies to a finite
mirror path, where the orbit can repeat only after the last charged state. -/
theorem tail_of_bands {S : Finset ℕ}
    (packed : ∀ (s : Finset ℕ), s ⊆ S → ∀ i : ℕ, (∀ x ∈ s, 8192^i ≤ x) →
      (∀ x ∈ s, x < 8192^(i+1)) → s.card ≤ 2*6561^(i+1))
    (r : ℕ) (lo : ∀ x ∈ S, 8192^r ≤ x) :
    ∑ x ∈ S, charge x ≤ 22000*(6561/8192:ℚ)^r := by
  obtain ⟨b,hb⟩ := S.finite_toSet.bddAbove
  have aux (d : ℕ) (s : Finset ℕ) (r : ℕ) (sub : s ⊆ S)
      (lo : ∀ x ∈ s, 8192^r ≤ x) (hi : ∀ x ∈ s, x < 8192^(r+d)) :
      ∑ x ∈ s, charge x ≤ 22000*(6561/8192:ℚ)^r := by
    induction d generalizing r s with
    | zero =>
      have empty : s = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        (hi x hx).not_ge (lo x hx)
      rw [empty,sum_empty]
      positivity
    | succ d ih =>
      let p (x : ℕ) := x < 8192^(r+1)
      have low (x : ℕ) (hx : x ∈ s.filter p) := lo x (mem_filter.mp hx).1
      have bottom := band r (packed _ ((filter_subset p s).trans sub) r low
        (fun _ hx => (mem_filter.mp hx).2)) low
      have rest := ih _ (r+1) ((filter_subset (fun x => ¬p x) s).trans sub)
        (fun _ hx => le_of_not_gt (mem_filter.mp hx).2)
        (fun x hx => by rw [show r+1+d = r+d.succ by omega];exact hi x (mem_filter.mp hx).1)
      rw [←sum_filter_add_sum_filter_not s p charge]
      calc
        _ ≤ _ := add_le_add bottom rest
        _ = (4374+22000*(6561/8192:ℚ))*(6561/8192:ℚ)^r := by rw [pow_succ];ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  apply aux b S r (by exact fun _ h => h) lo
  intro x hx
  exact (show x≤b from hb hx).trans_lt ((Nat.lt_pow_self (by decide : 1<8192)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left b r)))

/-- This works with any finite selection of visited states in the tail,
regardless of how often the path crosses a height boundary. -/
theorem tail {n : ℕ} (fr : Function.Injective (walk n)) {s : Finset ℕ} (onPath : Along n s)
    (r : ℕ) (lo : ∀ x ∈ s, 8192^r ≤ x) :
    ∑ x ∈ s, charge x ≤ 22000*(6561/8192:ℚ)^r := by
  exact tail_of_bands (fun _ sub _ _ hi => visits fr _ (onPath.subset sub) hi) r lo

/-- Total upper multiplier from rounding on a collection of states. -/
def correction (s : Finset ℕ) : ℚ := ∏ x ∈ s, (1+charge x)

private theorem correction_insert {s : Finset ℕ} {x : ℕ} (hx : x ∉ s) :
    correction (insert x s) = (1+charge x)*correction s := prod_insert hx

private theorem correction_nonneg (s : Finset ℕ) : 0 ≤ correction s := by
  induction s using Finset.induction_on with
  | empty => simp [correction]
  | @insert x s hx ih =>
    rw [correction_insert hx]
    exact mul_nonneg (add_nonneg zero_le_one (charge_nonneg x)) ih

private theorem linear (s : Finset ℕ) :
    correction s ≤ 1 + correction s * ∑ x ∈ s, charge x := by
  induction s using Finset.induction_on with
  | empty => simp [correction]
  | @insert x s hx ih =>
    have mono : correction s ≤ correction (insert x s) := by
      rw [correction_insert hx,mul_comm]
      exact le_mul_of_one_le_right (correction_nonneg s) (le_add_of_nonneg_right (charge_nonneg x))
    calc
      _ = correction s + correction s * charge x := by rw [correction_insert hx];ring
      _ ≤ 1 + correction s * (∑ y ∈ s, charge y) + correction s * charge x :=
        add_le_add_left ih _
      _ = 1 + correction s * ∑ y ∈ insert x s, charge y := by rw [sum_insert hx];ring
      _ ≤ _ := by
        gcongr
        exact sum_nonneg (fun y _ => charge_nonneg y)

/-- The whole correction above a fixed height is at most two. -/
theorem high_correction {n : ℕ} (fr : Function.Injective (walk n)) {s : Finset ℕ}
    (onPath : Along n s) (lo : ∀ x ∈ s, 8192^51 ≤ x) : correction s ≤ 2 := by
  have small := (tail fr onPath 51 lo).trans (show (22000:ℚ)*(6561/8192)^51 ≤ 1/2 by
    norm_num)
  have h : correction s ≤ 1 + correction s * (1/2) :=
    (linear s).trans (add_le_add_right (mul_le_mul_of_nonneg_left small (correction_nonneg _)) 1)
  calc
    _ = 2*correction s-correction s := by ring
    _ ≤ 2*(1+correction s*(1/2))-correction s := by gcongr
    _ = 2 := by ring

private theorem paid {x : ℕ} (hx : 0 < x) : (3*(x:ℚ))*charge x=1 :=
  mul_one_div_cancel (by positivity)

/-- The small factors telescope when the states are sorted by value. -/
private theorem one_cube {x : ℕ} (hx : 0<x) :
    (1+charge x)^3*((x:ℚ)-1) ≤ x := by
  let w := charge x
  have hw := charge_nonneg x
  have h : 3*(x:ℚ)*w = 1 := paid hx
  have pos : 0 ≤ 2*w + (8/3)*w^2 + w^3 := by
    change 0 ≤ w at hw
    positivity
  calc
    _ ≤ (1+w)^3*((x:ℚ)-1) + (2*w + (8/3)*w^2 + w^3) := le_add_of_nonneg_right pos
    _ = x + (3*(x:ℚ)*w-1)*(1+w+w^2/3) := by ring
    _ = _ := by rw [h];ring

private theorem low_cube (s : Finset ℕ) (b : ℕ) (hb : 1≤b)
    (rangeOk : ∀ x ∈ s, 1 < x ∧ x ≤ b) : (correction s)^3 ≤ b := by
  induction s using Finset.induction_on_max generalizing b with
  | empty =>
    simp only [correction,prod_empty,one_pow]
    exact_mod_cast hb
  | insert a s smaller ih =>
    obtain ⟨alo,ahi⟩ := rangeOk a (mem_insert_self _ _)
    have new : a ∉ s := fun h => (smaller a h).false
    have step : (correction s)^3 ≤ (a:ℚ)-1 := by
      rw [←Nat.cast_one (R:=ℚ),←Nat.cast_sub (by omega : 1≤a)]
      exact ih (a-1) (by omega) (fun x hx =>
        ⟨(rangeOk x (mem_insert_of_mem hx)).1,by have := smaller x hx;omega⟩)
    rw [correction_insert new,mul_pow]
    have hw := charge_nonneg a
    exact (mul_le_mul_of_nonneg_left step (by positivity)).trans
      ((one_cube (by omega : 0<a)).trans (by exact_mod_cast ahi))

private theorem above_one {n : ℕ} (fr : Function.Injective (walk n)) (i : ℕ) :
    1 < walk n i := by
  by_contra! h
  have repeat' : walk n (2+i) = walk n i := by
    rw [walk,Function.iterate_add_apply]
    change (shortcut^[2]) (walk n i) = walk n i
    rcases show walk n i=0 ∨ walk n i=1 by omega with e|e <;> rw [e] <;> decide
  have := fr repeat'
  omega

/-- Independent of the number, order, and maximum of the visited states. -/
theorem uniform {n : ℕ} (fr : Function.Injective (walk n)) {s : Finset ℕ}
    (onPath : Along n s) : correction s ≤ 2^222 := by
  let p (x : ℕ) := x < 8192^51
  let lo := s.filter p
  let hi := s.filter fun x => ¬p x
  have upper : correction hi ≤ 2 :=
    high_correction fr (onPath.subset (filter_subset _ s)) fun _ hx =>
      le_of_not_gt (mem_filter.mp hx).2
  have lower : correction lo ≤ 2^221 := by
    apply (pow_le_pow_iff_left₀ (correction_nonneg _) (by positivity) (by decide : 3≠0)).mp
    have h : (correction lo)^3 ≤ ((8192^51:ℕ):ℚ) := by
      apply low_cube _ _ (Nat.pow_pos (by decide))
      intro x hx
      obtain ⟨mem,bound⟩ := mem_filter.mp hx
      obtain ⟨i,rfl⟩ := onPath x mem
      exact ⟨above_one fr i,le_of_lt bound⟩
    refine h.trans_eq ?_
    rw [Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
    rw [show (8192:ℚ) = 2^13 by norm_num,←pow_mul]
  have split : correction lo * correction hi = correction s :=
    prod_filter_mul_prod_filter_not s p _
  rw [←split,show (2:ℚ)^222 = 2^221*2 by rw [pow_succ]]
  exact mul_le_mul lower upper (correction_nonneg _) (by positivity)

private theorem step (x : ℕ) (pos : 0 < x) :
    (2:ℚ)*shortcut x ≤ (3:ℚ)^(oddUpdate x)*x*(1+charge x) := by
  by_cases even : x%2=0
  · have h : (2:ℚ)*shortcut x = x := by
      exact_mod_cast (show 2*shortcut x=x by simp [shortcut,even];omega)
    rw [h,show oddUpdate x=0 by simp [oddUpdate,even],pow_zero,one_mul]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right (charge_nonneg x))
  · have h : (2:ℚ)*shortcut x = 3*x+1 := by
      exact_mod_cast (show 2*shortcut x=3*x+1 by simp [shortcut,even];omega)
    rw [h,show oddUpdate x=1 by simp [oddUpdate,even],pow_one,mul_add,mul_one,paid pos]

/-- Including every state among the charges avoids any choice of an odd sublist. -/
private theorem transport {n : ℕ} (fr : Function.Injective (walk n)) (t : ℕ) :
    (2:ℚ)^t * walk n t ≤ (3:ℚ)^(odds t n)*n * correction ((range t).image (walk n)) := by
  induction t with
  | zero => simp [walk,odds,shortcutProfile,correction]
  | succ t ih =>
    let x := walk n t
    have fresh : x ∉ (range t).image (walk n) := by
      intro h
      obtain ⟨i,hi,e⟩ := mem_image.mp h
      exact (mem_range.mp hi).ne (fr e)
    have nxt : walk n (t+1) = shortcut x := Function.iterate_succ_apply' _ _ _
    rw [nxt,odds_next,range_add_one,image_insert,correction_insert fresh,
      pow_add (3:ℚ),pow_succ (2:ℚ) t]
    change (2:ℚ)^t * 2 * shortcut x ≤
      (3:ℚ)^(odds t n) * 3^(oddUpdate x) * n * ((1+charge x)*_)
    have nn := charge_nonneg x
    calc
      _ = (2:ℚ)^t * (2 * shortcut x) := by ring
      _ ≤ (2:ℚ)^t * ((3:ℚ)^(oddUpdate x)*x*(1+charge x)) :=
        mul_le_mul_of_nonneg_left (step x (by have := above_one fr t;unfold x;omega)) (by positivity)
      _ = ((2:ℚ)^t * x) * (3^(oddUpdate x)*(1+charge x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = _ := by ring

/-- On a nonrepeating path the total rounding loss is bounded for all times. -/
theorem height {n : ℕ} (fr : Function.Injective (walk n)) (t : ℕ) :
    2^t * walk n t ≤ 3^(odds t n)*n*2^222 := by
  have onPath : Along n ((range t).image (walk n)) := by
    intro x hx
    obtain ⟨i,_,e⟩ := mem_image.mp hx
    exact ⟨i,e⟩
  have h := (transport fr t).trans (mul_le_mul_of_nonneg_left (uniform fr onPath) (by positivity))
  exact_mod_cast h

/-- On an injective orbit only finitely many times have multiplier at most A. -/
theorem grows {n : ℕ} (fr : Function.Injective (walk n)) (A : ℕ) :
    ∃ T, ∀ t ≥ T, A*2^t < 3^odds t n := by
  let M := A*n*2^222
  obtain ⟨b,hb⟩ := ((Set.finite_Iic M).preimage fr.injOn).bddAbove
  refine ⟨b+1,fun t ht => ?_⟩
  by_contra! h
  have small : walk n t ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
    calc
      _ ≤ _ := height fr t
      _ ≤ A*2^t*n*2^222 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
      _ = _ := by unfold M;ring
  have : t≤b := hb (show t ∈ walk n ⁻¹' Set.Iic M from small)
  omega

private theorem bounded_of_repeat {n i j : ℕ} (lt : i < j) (eq : walk n i = walk n j) :
    ∃ M, ∀ t, walk n t ≤ M := by
  obtain ⟨M,hM⟩ := ((range j).image (walk n)).finite_toSet.bddAbove
  refine ⟨M,fun t => ?_⟩
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases early : t < j
    · exact hM (mem_image.mpr ⟨t,mem_range.mpr early,rfl⟩)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt early)
    have shift : walk n (j+d) = walk n (d+i) := by
      rw [Nat.add_comm j d,walk,walk,Function.iterate_add_apply,Function.iterate_add_apply]
      exact congrArg (shortcut^[d]) eq.symm
    rw [shift]
    exact ih _ (by omega)

private theorem drift (x : ℕ) : 3^oddUpdate x*(5*x+3) ≤ 2*(5*shortcut x+2) := by
  unfold oddUpdate shortcut
  split <;> norm_num <;> omega

/-- A bounded path has the opposite limit. The extra unit in the
potential gives a simple linear estimate without knowing the period. -/
theorem decays {n M : ℕ} (bound : ∀ t, walk n t ≤ M) (A : ℕ) :
    ∀ t > A*(5*M+2)*(M+1), A*3^odds t n < 2^t := by
  have aux (t : ℕ) : t*3^odds t n ≤ 2^t*(5*walk n t+2)*(M+1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      let x := walk n t
      have extra : 3^odds t n ≤ 2^t*(M+1) := by
        calc
          _ ≤ 3^odds t n * (n+1) := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ 2^t*(x+1) := (envelope t n).1
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (bound t) _)
      have nxt : walk n (t+1) = shortcut x := Function.iterate_succ_apply' _ _ _
      rw [nxt,odds_next,pow_add (3:ℕ)]
      change (t+1)*(3^odds t n*3^oddUpdate x) ≤ 2^(t+1)*(5*shortcut x+2)*(M+1)
      calc
        _ = (t*3^odds t n + 3^odds t n)*3^oddUpdate x := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add ih extra)
        _ = (2^t*(M+1))*(3^oddUpdate x*(5*x+3)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (drift x)
        _ = _ := by rw [pow_succ];ring
  intro t ht
  apply Nat.lt_of_mul_lt_mul_right (a:=(5*M+2)*(M+1))
  calc
    _ = A*(5*M+2)*(M+1)*3^odds t n := by ring
    _ < t*3^odds t n := Nat.mul_lt_mul_of_pos_right ht (Nat.pow_pos (by decide))
    _ ≤ _ := aux t
    _ ≤ 2^t*(5*M+2)*(M+1) := by gcongr;exact bound t
    _ = _ := by ring

/-- The leading multiplier eventually leaves every closed interval in (0, ∞).
The repeated case includes the ordinary cycle at one and any other cycle. -/
theorem dichotomy (n : ℕ) :
    (Function.Injective (walk n) ∧ ∀ A : ℕ, ∃ T, ∀ t ≥ T, A*2^t < 3^odds t n) ∨
    ((∃ i j, i<j ∧ walk n i=walk n j) ∧ ∀ A : ℕ, ∃ T, ∀ t ≥ T, A*3^odds t n < 2^t) := by
  by_cases fr : Function.Injective (walk n)
  · exact .inl ⟨fr,grows fr⟩
  have rep : ∃ i j, i<j ∧ walk n i=walk n j := by
    unfold Function.Injective at fr
    push Not at fr
    obtain ⟨i,j,eq,ne⟩ := fr
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact ⟨i,j,lt,eq⟩
    · exact ⟨j,i,lt,eq.symm⟩
  refine .inr ⟨rep,fun A => ?_⟩
  obtain ⟨i,j,lt,eq⟩ := rep
  obtain ⟨M,hM⟩ := bounded_of_repeat lt eq
  exact ⟨A*(5*M+2)*(M+1)+1,decays hM A⟩

/-- The actual score at this round uses exactly the requested low bits of k.
Arbitrarily late dips below *one fixed* ceiling detect repetition exactly. -/
theorem fixed_iff (a k : ℕ) {A : ℕ} (ha : 1 ≤ A) :
    (∃ i j, i<j ∧ walk (start a k) i = walk (start a k) j) ↔
    ∀ B, ∃ b ≥ B, 3^score a (8*blocks b) (k%2^(8*blocks b)) ≤ A*2^(11+8*blocks b) := by
  rcases dichotomy (start a k) with ⟨fr,grow⟩ | ⟨rep,fall⟩
  · constructor
    · rintro ⟨i,j,lt,eq⟩
      exact False.elim (lt.ne (fr eq))
    · intro dips
      obtain ⟨T,hT⟩ := grow A
      obtain ⟨b,hb,low⟩ := dips T
      rw [score_period,score] at low
      exact False.elim ((hT (11+8*blocks b) (by unfold blocks;omega)).not_ge low)
  · refine ⟨fun _ B => ?_,fun _ => rep⟩
    obtain ⟨T,hT⟩ := fall 1
    let b := B+T
    refine ⟨b,by unfold b;omega,?_⟩
    rw [score_period,score]
    have h := hT (11+8*blocks b) (by unfold blocks b;omega)
    rw [Nat.one_mul] at h
    exact h.le.trans (Nat.le_mul_of_pos_left _ ha)

/-- A dip, a strong rise, then the familiar loop. A single rise cannot
certify nonrepetition. -/
theorem home_zero :
    walk 236201 2 = 177151 ∧ odds 2 236201 = 1 ∧
    walk 236201 12 = 10215476 ∧ odds 12 236201 = 11 ∧
    3^odds 2 236201 ≤ 2^2 ∧ 43*2^12 < 3^odds 12 236201 ∧
    walk 236201 129 = 1 ∧ walk 236201 131 = 1 := by
  decide +kernel

end CollatzMarks.Sparse
