import CollatzMarks.Mixed.Switch

/-! An exact boundary in a reverse comparison along a maximal rise.
If any halving intervenes, the shifted envelope is strict. In particular
the last integer of a higher band is never a possible incoming prefix. -/
namespace CollatzMarks.Mixed
open IntervalMap AfterTurn ExitBudget Reverse
open private envelope shifted_step profile_shift profile_end growth short_meeting count_le from CollatzMarks.Window

variable {i j w d p y e A B a b v x : ℕ}

/-- Equality in the shifted bound forces every shortcut to be odd. -/
theorem all_odd (eq : 3^(shortcutProfile i x).1*(x+1)=2^i*((shortcut^[i]) x+1)) :
    (shortcutProfile i x).1=i := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    let s := (shortcutProfile i (shortcut x)).1
    change 3^(s+oddUpdate x)*(x+1)=_ at eq
    rw [Function.iterate_succ_apply,pow_succ' 2,pow_add,Nat.mul_assoc,Nat.mul_assoc] at eq
    have exacts : 3^s*(3^(oddUpdate x)*(x+1)) ≤ 2*(3^s*(shortcut x+1)) :=
      (Nat.mul_le_mul_left _ (shifted_step x)).trans_eq (by ring)
    have bound := Nat.mul_le_mul_left 2 (envelope i (shortcut x)).1
    change 2*(3^s*(shortcut x+1))≤_ at bound
    have same := le_antisymm exacts (bound.trans eq.ge)
    rw [Nat.mul_left_comm 2] at same
    have tick := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^s) same
    have odd : oddUpdate x=1 := by
      by_cases even : x%2=0
      · rw [oddUpdate,shortcut,if_pos even,if_pos even,pow_zero,one_mul] at tick
        omega
      exact if_neg even
    have inner := Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      (le_antisymm bound (eq.ge.trans exacts))
    exact congrArg₂ Nat.add (ih inner) odd

private theorem add (p d i : ℕ) :
    (shortcutProfile (d+i) p).1=(shortcutProfile d p).1 +
      (shortcutProfile i ((shortcut^[d]) p)).1 := by
  induction d generalizing p with
  | zero => simp [shortcutProfile]
  | succ d ih =>
    simp only [Nat.succ_add,Function.iterate_succ_apply,shortcutProfile,ih]
    omega

theorem top (rise : 2^i∣w+1) (join : (shortcut^[i]) w=(shortcut^[d+i]) p)
    (rel : (shortcutProfile d p).1+i=(shortcutProfile (d+i) p).1+e)
    (full : (shortcutProfile d p).2+1=3^e*(w+1)) : e=0 := by
  let x := (shortcut^[d]) p
  rw [add] at rel
  rw [profile_end] at full
  rw [Nat.add_comm d i,Function.iterate_add_apply] at join
  have eq : 3^(shortcutProfile i x).1*(x+1)=2^i*((shortcut^[i]) x+1) := by
    have split : (shortcutProfile i x).1+e=i := by unfold x;omega
    unfold x
    rw [←join,growth rise,full,←Nat.mul_assoc,←pow_add,split]
  have high := all_odd eq
  unfold x at high
  omega

/-- No test on a positive band is needed at its last integer. -/
def Strict (a b A B : ℕ) : Prop :=
  ∀ x≤a, ∀ d>0, ∀ e : ℕ,
    3^e*b≤(shortcutProfile d x).2 →
    (shortcutProfile d x).2+1≤3^e*(b+1) →
    ((shortcutProfile d x).2+1=3^e*(b+1) → e=0) →
    x=a ∧ A*3^(shortcutProfile d x).1≤2^d*3^e*B

theorem Strict.control (f : Strict a b A B) (slack : A*(b+1)≤B*(a+2))
    (positive : 0<d)
    (lo : 3^e*b≤(shortcutProfile d x).2)
    (hi : (shortcutProfile d x).2+1≤3^e*(b+1))
    (endpt : (shortcutProfile d x).2+1=3^e*(b+1) → e=0) :
    a≤x ∧ A*3^(shortcutProfile d x).1≤2^d*3^e*B := by
  by_cases le : x≤a
  · obtain ⟨eq,price⟩ := f _ le d positive _ lo hi endpt
    exact ⟨eq.ge,price⟩
  have env := (envelope d x).1
  rw [←profile_end] at env
  refine ⟨by omega, Nat.le_of_mul_le_mul_right ?_ (by omega : 0<x+1)⟩
  calc
    _ = A*(3^(shortcutProfile d x).1*(x+1)) := by ring
    _ ≤ A*(2^d*(3^e*(b+1))) := Nat.mul_le_mul_left _ (env.trans (Nat.mul_le_mul_left _ hi))
    _ = 2^d*3^e*(A*(b+1)) := by ring
    _ ≤ 2^d*3^e*(B*(x+1)) := Nat.mul_le_mul_left _
      (slack.trans (Nat.mul_le_mul_left B (by omega)))
    _ = _ := by ring

theorem Strict.shield (f : Strict a b A B) (slack : A*(b+1)≤B*(a+2))
    (le : A*v+a≤B*v+b) (rise : 2^i∣B*v+b+1)
    (div : 3^((shortcutProfile j p).1-i)∣B*v)
    (join : (shortcut^[i]) (B*v+b)=(shortcut^[j]) p) : A*v+a≤p := by
  rcases le_or_gt j i with l|gt
  · exact le.trans (short_meeting rise l join)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' gt.le
  obtain ⟨e,rel,lo,hi⟩ := band rise join
  have enough : 3^(shortcutProfile d p).1∣3^e*B*v := by
    have need : (shortcutProfile d p).1≤e+((shortcutProfile (d+i) p).1-i) := by omega
    rw [Nat.mul_assoc]
    refine (pow_dvd_pow 3 need).trans ?_
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ div
  obtain ⟨x,t,eq,change,small,large⟩ := reduce enough lo hi
  have boundary (h : (shortcutProfile d x).2+1=3^e*(b+1)) : e=0 := by
    apply top rise join rel
    rw [eq,profile_shift]
    dsimp only
    rw [change,Nat.add_assoc,h]
    ring
  obtain ⟨base,slope⟩ := f.control slack (by omega) small large boundary
  have pay : A*v≤2^d*t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<3^(shortcutProfile d x).1 by positivity)
    calc
      _ = A*3^(shortcutProfile d x).1*v := by ring
      _ ≤ 2^d*3^e*B*v := Nat.mul_le_mul_right v slope
      _ = _ := by rw [Nat.mul_left_comm (3^_) (2^_),change];ring
  rw [eq]
  exact Nat.add_le_add pay base

end CollatzMarks.Mixed
