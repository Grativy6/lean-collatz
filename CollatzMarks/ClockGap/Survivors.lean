import CollatzMarks.ClockGap.Net

/-! The previous always-rising child was on the odd side of 852989.
After that first child is removed, use one fall and then a sufficiently
long rise. This witness has a later drop of its own. -/
namespace CollatzMarks.ClockGap
open Side LocalFloor Thin
open private profile_end profile_shift from CollatzMarks.Window
variable {d a t r : ℕ}

theorem rise_cost {x j : ℕ} (rise : 2^j∣x+1) : odds j x=j := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    obtain ⟨v,eq⟩ := rise
    rw [pow_succ',Nat.mul_assoc] at eq
    have odd : x%2≠0 := by omega
    have next : 2^j∣shortcut x+1 :=
      ⟨3*v,by rw [shortcut,if_neg odd,Nat.mul_left_comm];omega⟩
    change odds j (shortcut x)+oddUpdate x=_
    rw [ih next,oddUpdate,if_neg odd]

theorem stay (pick : selected r 0 t) (length : d≤r) : passes d (home t) := by
  intro j le
  cases j with
  | zero =>
    have h : key (home t)∈live := by rw [even_index,fixed];exact current
    exact LocalFloor.opening h 0 le_rfl
  | succ j =>
    have go : shortcutProfile 12 (home t)=(8,turn t) := by
      rw [show home t=2^12*(2187*t)+852989 by unfold home;ring,profile_shift,
        show shortcutProfile 12 852989=(8,1366328) by decide +kernel]
      exact Prod.ext rfl (by unfold turn;dsimp;ring)
    have a1 : odds 12 (home t)=8 := by unfold odds;rw [go]
    have a2 : (shortcut^[12]) (home t)=turn t := by rw [←profile_end,go]
    have odd := rise_cost ((pow_dvd_pow _ (by omega : j≤r)).trans (Side.run pick))
    rw [show 11+j.succ=12+j by omega,score_add,a1,a2,odd]
    have high : ∀ v, extra v≤1097 := by intro v;unfold extra;split <;> decide
    have := high (digit (12+j) (home t))
    unfold bar;omega

theorem uncovered (pick : selected r 0 t) (big : 200≤r) : ¬caught (2*t) := by
  have no := (delayed pick).1 _ (ClockGap.smaller t).1 (ClockGap.smaller t).2
  rintro (odd|⟨l,mem,eq⟩)
  · omega
  rw [Nat.mul_div_cancel_left t (by decide : 0<2)] at eq
  have short := (by decide +kernel : ∀ u∈lanes, whenAt u.rises u.shift≤415) _ mem
  have hit := (Lane.first (checked_lanes l mem) eq).1
  exact no ⟨_,(by omega : whenAt l.rises l.shift ≤ 20+2*r),_,hit.1,hit.2.le⟩

theorem survives (pick : selected r 0 t) (big : 200≤r) (length : d≤r) :
    start 852989 ((2*t)%2^d)∈remainingCells d := by
  rw [membership,net_at (by decide)]
  have h1 : ¬tag d (start 852989 (2*t)) := by
    rintro ⟨k,j,_,_,_,eq⟩
    unfold Climbs.Home.root start at eq;omega
  refine ⟨⟨current,by rw [←even_index];exact stay pick length,h1⟩,?_⟩
  intro hit
  have small : start 852989 ((2*t)%2^d)<period d := by
    have h := Nat.mul_le_mul_left 4478976 (Nat.mod_lt (2*t) (Nat.two_pow_pos d))
    change 4478976*((2*t)%2^d+1)≤_ at h
    unfold start period;omega
  have same : start 852989 (2*t)%period d=start 852989 ((2*t)%2^d) := by
    have e : start 852989 ((2*t)%2^d)+period d*(2*t/2^d)=start 852989 (2*t) := by
      unfold start period
      rw [Nat.add_assoc,Nat.mul_assoc,←Nat.mul_add,Nat.mod_add_div]
    rw [←e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  rw [←same,paid_period] at hit
  obtain ⟨j,eq,ok⟩ := paid_route hit
  have : j=2*t := by unfold start at eq;omega
  subst j
  exact uncovered pick big ok

theorem each_parent (small : a<4478976) (current : key a∈live) (d : ℕ) :
    ∃ j<2^d, start a j∈remainingCells d := by
  by_cases eq : a=852989
  · subst a
    obtain ⟨t,pick⟩ := choose_both (d+200) 0
    exact ⟨_,Nat.mod_lt _ (Nat.two_pow_pos _),survives pick (by omega) (by omega)⟩
  obtain ⟨j,lt,keep⟩ := left_in_every small current d
  refine ⟨j,lt,membership.mpr ⟨keep,?_⟩⟩
  intro paid
  obtain ⟨u,same,_⟩ := paid_route paid
  unfold start at same;omega

end CollatzMarks.ClockGap
