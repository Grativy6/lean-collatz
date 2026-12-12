import CollatzMarks.IntervalMap.Family

/-! Compare a smaller candidate with an entire rising trajectory.
The prefix length d below belongs to the other path. It can exceed
the rise length. -/
namespace CollatzMarks.AfterTurn
open private profile_shift profile_end envelope intercept_lt count_le growth short_meeting
  from CollatzMarks.Window

/-- A band is considered only on the finite set of small starts 0..a.
The time and power parameters are unrestricted. -/
def Safe (a b A B : ℕ) : Prop :=
  ∀ x≤a, ∀ d>0, ∀ e : ℕ,
    3^e*b ≤ (shortcutProfile d x).2 →
    (shortcutProfile d x).2+1 ≤ 3^e*(b+1) →
    x=a ∧ A*3^(shortcutProfile d x).1 ≤ 2^d*3^e*B

/-- The first two linear bounds handle the large start and its potential
intercept. The third condition handles the exceptional small starts. -/
structure Fence (a b A B : ℕ) : Prop where
  low : a≤b
  slope : A≤B
  slack : A*(b+1)≤B*(a+2)
  safe : Safe a b A B

variable {a b A B d e p i j w v : ℕ}

/-- Let U be the shortcut. Meeting the i-th point of a maximal rise at
time d+i forces U^d(p) into a narrow interval with endpoints scaled
by one and the same power of three. -/
theorem band (rise : 2^i ∣ w+1)
    (meet : (shortcut^[i]) w=(shortcut^[d+i]) p) :
    ∃ e : ℕ, (shortcutProfile d p).1 + i = (shortcutProfile (d+i) p).1 + e ∧
      3^e*w ≤ (shortcutProfile d p).2 ∧
      (shortcutProfile d p).2+1 ≤ 3^e*(w+1) := by
  let y := (shortcut^[d]) p
  let s := (shortcutProfile i y).1
  have turn : (shortcut^[i]) w=(shortcut^[i]) y := by
    rw [Nat.add_comm d i,Function.iterate_add_apply] at meet;exact meet
  have high := growth rise
  rw [turn] at high
  have fac : 3^i=3^s*3^(i-s) := by rw [←pow_add,Nat.add_sub_of_le (count_le i y)]
  obtain ⟨left,right⟩ := envelope i y
  change 3^s*(y+1)≤_ at left
  change _≤3^s*y+3^i at right
  rw [high,fac,Nat.mul_assoc] at left
  rw [high,fac,Nat.mul_assoc,←Nat.mul_add] at right
  have pos : 0<3^s := by positivity
  have low := Nat.le_of_mul_le_mul_left right pos
  rw [Nat.mul_succ] at low
  rw [profile_end]
  have compose (x m n : ℕ) : (shortcutProfile (m+n) x).1 =
      (shortcutProfile m x).1+(shortcutProfile n ((shortcut^[m]) x)).1 := by
    induction m generalizing x with
    | zero => simp [shortcutProfile]
    | succ m rec =>
      simp only [Nat.succ_add,Function.iterate_succ_apply,shortcutProfile,rec]
      omega
  refine ⟨i-s,?_,by change 3^(i-s)*w≤y;omega,Nat.le_of_mul_le_mul_left left pos⟩
  rw [compose]
  change (shortcutProfile d p).1+i=(shortcutProfile d p).1+s+(i-s)
  have size : s ≤ i := count_le i y
  omega

/-- Subtracting the shared multiple gives a genuine nonnegative
prefix at the same clocks. This is where the ternary digits are used. -/
theorem reduce (div : 3^(shortcutProfile d p).1∣3^e*B*v) (low : 3^e*(B*v+b) ≤ (shortcutProfile d p).2)
    (high : (shortcutProfile d p).2+1 ≤ 3^e*(B*v+b+1)) :
    ∃ x t : ℕ, p=2^d*t+x ∧ 3^(shortcutProfile d x).1*t=3^e*B*v ∧
      3^e*b≤(shortcutProfile d x).2 ∧ (shortcutProfile d x).2+1≤3^e*(b+1) := by
  let m := 2^d
  let r := p%m
  let q := p/m
  let G := 3^(shortcutProfile d r).1
  have eq : 2^d*q+r=p := Nat.div_add_mod p _
  have line := profile_shift d q r
  rw [eq] at line
  rw [line] at div
  obtain ⟨t,ht⟩ : G∣3^e*B*v := div
  rw [line,Nat.mul_add,←Nat.mul_assoc,ht] at low
  rw [line, Nat.add_assoc (B*v),Nat.mul_add,←Nat.mul_assoc,ht] at high
  have small : (shortcutProfile d r).2<G := intercept_lt _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))
  change G*t+3^e*b ≤ G*q+(shortcutProfile d r).2 at low
  change G*q+(shortcutProfile d r).2+1 ≤ G*t+3^e*(b+1) at high
  have le : t≤q := by
    by_contra! lt
    have := Nat.mul_le_mul_left G (show q+1≤t by omega)
    rw [Nat.mul_succ] at this
    omega
  obtain ⟨s,qs⟩ := Nat.exists_eq_add_of_le le
  rw [qs,Nat.mul_add] at low high
  rw [qs,Nat.mul_add] at eq
  refine ⟨2^d*s+r,t,by omega,?_,?_,?_⟩ <;>
    rw [profile_shift] <;> dsimp only <;> first | exact ht.symm | unfold G at *;omega

/-- Above a the ordinary envelope supplies the slope bound, so no
trajectory of a larger intercept enters the finite check. -/
theorem Safe.control (f : Safe a b A B) (slack : A*(b+1)≤B*(a+2))
    (positive : 0<d) {x : ℕ}
    (lo : 3^e*b≤(shortcutProfile d x).2)
    (hi : (shortcutProfile d x).2+1≤3^e*(b+1)) :
    a≤x ∧ A*3^(shortcutProfile d x).1≤2^d*3^e*B := by
  by_cases le : x≤a
  · obtain ⟨same,price⟩ := f x le d positive e lo hi
    exact ⟨same.ge,price⟩
  have env := (envelope d x).1
  rw [←profile_end] at env
  refine ⟨by omega, Nat.le_of_mul_le_mul_right ?_ (by omega : 0<x+1)⟩
  calc
    _ = A*(3^(shortcutProfile d x).1*(x+1)) := by ring
    _ ≤ A*(2^d*(3^e*(b+1))) :=
      Nat.mul_le_mul_left _ (env.trans (Nat.mul_le_mul_left _ hi))
    _ = 2^d*3^e*(A*(b+1)) := by ring
    _ ≤ 2^d*3^e*(B*(x+1)) := Nat.mul_le_mul_left _
      (slack.trans (Nat.mul_le_mul_left B (by omega)))
    _ = _ := by ring

/-- The comparison on longer paths works even when the reference
path itself starts below the threshold. -/
theorem Safe.late (f : Safe a b A B) (slack : A*(b+1)≤B*(a+2)) (long : i<j) (rise : 2^i ∣ B*v+b+1)
    (div : 3^((shortcutProfile j p).1-i)∣B*v)
    (meet : (shortcut^[i]) (B*v+b)=(shortcut^[j]) p) : A*v+a≤p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' long.le
  obtain ⟨e,rel,lo,hi⟩ := band rise meet
  have enough : 3^(shortcutProfile d p).1∣3^e*B*v := by
    have le : (shortcutProfile d p).1≤e+((shortcutProfile (d+i) p).1-i) := by omega
    rw [Nat.mul_assoc]
    refine (pow_dvd_pow 3 le).trans ?_
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ div
  obtain ⟨x,t,eq,change,small,large⟩ := reduce enough lo hi
  obtain ⟨base,slope⟩ := f.control slack (by omega) small large
  have paid : A*v≤2^d*t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<3^(shortcutProfile d x).1 by positivity)
    calc
      _ = A*3^(shortcutProfile d x).1*v := by ring
      _ ≤ 2^d*3^e*B*v := Nat.mul_le_mul_right v slope
      _ = _ := by rw [Nat.mul_left_comm (3^_) (2^_),change];ring
  rw [eq]
  exact Nat.add_le_add paid base

theorem Fence.no_short (f : Fence a b A B) (rise : 2^i ∣ B*v+b+1)
    (div : 3^((shortcutProfile j p).1-i)∣B*v)
    (meet : (shortcut^[i]) (B*v+b)=(shortcut^[j]) p) : A*v+a≤p := by
  rcases le_or_gt j i with le|gt
  · exact (Nat.add_le_add (Nat.mul_le_mul_right _ f.slope) f.low).trans (short_meeting rise le meet)
  exact f.safe.late f.slack gt rise div meet

end CollatzMarks.AfterTurn
