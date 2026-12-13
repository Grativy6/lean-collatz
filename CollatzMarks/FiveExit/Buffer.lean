import CollatzMarks.FiveExit.Guard

/-! At smaller scales parity protects the band. Higher up, use
the forward orbit of one more possible ternary representative.
The strict upper boundary of two is sharp already at scale zero. -/
namespace CollatzMarks.FiveExit.Fork
open Beyond Entrance Reverse Thin Incoming
open private envelope profile_end from CollatzMarks.Window
variable {k n q L m b w d : ℕ}

def Quiet (k : ℕ) := ∀ v≤k+1, ∀ t, (shortcut^[t]) v<4*(k+2)

theorem quiet_small (small : k≤1) : Quiet k := by
  intro v low t
  have stay : (shortcut^[t]) v≤2 := by
    induction t with
    | zero => rw [Function.iterate_zero_apply];omega
    | succ t ih =>
      rw [Function.iterate_succ_apply',shortcut]
      split <;> omega
  omega

theorem quiet_six : Quiet 6 := by
  let S := [0,1,2,3,4,5,6,7,8,10,11,13,17,20,26]
  have closed : ∀ v∈S, shortcut v∈S ∧ v<4*(6+2) := by decide +kernel
  intro v low t
  have stay : (shortcut^[t]) v∈S := by
    induction t with
    | zero =>
      rw [Function.iterate_zero_apply]
      exact (by decide : ∀ u∈List.range 8, u∈S) v (List.mem_range.mpr (by omega))
    | succ t ih => rw [Function.iterate_succ_apply'];exact (closed _ ih).1
  exact (closed _ stay).2

theorem protect {a : ℕ} (src : n=3^d*q+k) (odd : (L*n+w)%2=1)
    (live : 0<w) (short : w<L*(a+1))
    (safe : ∀ v<k+a, ∀ t, (shortcut^[t]) v<L*k+w) :
    ¬Sender n (L*n+w) d := by
  rintro ⟨p,_,small,j,hit,paid⟩
  obtain ⟨t,go,clock⟩ := Cycle.ordinary_to_short odd hit
  have cost := (profile_bill t p).1
  rw [clock] at cost
  let e := odds t p
  have le : e≤d := cost.ge.trans paid
  obtain ⟨Q,base⟩ : ∃ Q, n=3^e*Q+k := by
    obtain ⟨u,div⟩ := pow_dvd_pow 3 le
    exact ⟨u*q,by rw [←Nat.mul_assoc,←div,src]⟩
  have value : (shortcut^[t]) p=3^e*(L*Q)+(L*k+w) := by rw [go,base];ring
  obtain ⟨v,_,shift,prof⟩ := Second.peel (by omega : 0<L*k+w) value (rfl : odds t p=e)
  have gt : k+a≤v := by
    by_contra! close
    have stay := safe v close t
    rw [←profile_end,prof] at stay
    exact (lt_irrefl _) stay
  have step := (envelope t v).1
  rw [←profile_end,prof] at step
  change 3^e*(v+1)≤2^t*(L*k+w+1) at step
  have top : L*k+w+1≤L*(v+1) := by
    have high := Nat.mul_le_mul_left L (by omega : k+(a+1)≤v+1)
    rw [Nat.mul_add L k] at high
    omega
  have price : 3^e≤2^t*L := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos v)
    rw [Nat.mul_assoc];exact step.trans (Nat.mul_le_mul_left _ top)
  rw [base,shift,←Nat.mul_assoc] at small
  exact small.not_ge (Nat.add_le_add (Nat.mul_le_mul_right _ price) (by omega))

theorem Quiet.outer (safe : Quiet k) (src : n=3^d*q+k)
    (odd : (L*n+w)%2=1) (width : 4≤L) (low : 2*L≤w) (short : w<3*L) :
    ¬Sender n (L*n+w) d := by
  apply protect (a:=2) src odd (by omega) (by omega)
  intro v lo t
  have stay := safe v (by omega) t
  have := Nat.mul_le_mul_right (k+2) width
  rw [Nat.mul_add L] at this
  omega

theorem Quiet.extend (safe : Quiet k) (src : n=3^d*q+k)
    (slim : Band n n d 8 8) (odd : n%2=1) (unit : 0<m) (lim : b<2*m) :
    Band n n d m b := by
  refine ⟨unit,le_rfl,?_⟩
  intro h y low high shape
  by_cases inner : y+1≤2^h*(n+2)
  · apply slim.block h y low _ shape
    rw [←Nat.mul_succ,Nat.mul_left_comm (2^h)]
    exact Nat.mul_le_mul_left 8 inner
  have bound : y+1<2^h*(n+3) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=m)
    apply lt_of_le_of_lt high
    rw [Nat.mul_left_comm m]
    exact Nat.mul_lt_mul_of_pos_left (by rw [Nat.mul_add,Nat.mul_add m n 3];omega) (Nat.two_pow_pos _)
  have par := shape.resolve_right (by
    have := Nat.le_mul_of_pos_left (n+2) (Nat.two_pow_pos h)
    omega)
  have enough : 2≤h := by
    by_contra! tiny
    interval_cases h <;> norm_num at inner bound <;> omega
  have big := Nat.pow_le_pow_right (by decide : 0<2) enough
  rw [Nat.mul_add] at inner bound
  let u := y-2^h*n
  have sum : 2^h*n+u=y := by unfold u;omega
  have no := safe.outer src (show (2^h*n+u)%2=1 by rwa [sum]) big
    (by unfold u;omega) (by unfold u;omega)
  rwa [sum] at no

theorem wide (odd : n%2=1) (tag : n%3^d≤1) (unit : 0<m) (lim : b<2*m) :
    Band n n d m b :=
  (quiet_small tag).extend (Nat.div_add_mod n (3^d)).symm (initial odd tag (by decide)) odd unit lim

theorem edge (odd : n%2=1) (tag : n%3^d=0) (large : 3<n) (live : 0<d) :
    Band n n d m b ↔ 0<m ∧ b<2*m := by
  have div : 3∣n := (dvd_pow_self _ live.ne').trans (Nat.dvd_of_mod_eq_zero tag)
  constructor
  · intro band
    refine ⟨band.unit,?_⟩
    by_contra! past
    have no := band.block 0 (n+2) (by simp) (by
      rw [pow_zero,one_mul,show n+2+1=n+1+2 by omega,Nat.mul_add m _ 2];omega) (.inl (by omega))
    let p := 2*(n/3)+1
    apply no
    refine ⟨p,by unfold p;omega,by unfold p;omega,2,?_,?_⟩
    · change collatzStep (collatzStep p)=_
      conv_lhs => arg 1;rw [collatzStep]
      rw [if_neg (by rw [Nat.even_iff];unfold p;omega),
        show 3*p+1=2*(n+2) by unfold p;omega]
      simp [collatzStep]
    simp [oddMoves,oddUpdate,collatzStep,show ¬Even p by rw [Nat.even_iff];unfold p;omega,
      show p%2≠0 by unfold p;omega,show (3*p+1)%2=0 by unfold p;omega]
    exact live
  rintro ⟨unit,lim⟩
  exact wide odd (by omega) unit lim

end CollatzMarks.FiveExit.Fork
