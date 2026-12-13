import CollatzMarks.MinusFive.Balance

/-! A visitor may spend additional odd moves before the suffix.
It then lands just above a binary multiple of the original.
The small ternary representative prevents that entrance. -/
namespace CollatzMarks.MinusFive
open Beyond Mirror Reverse Entrance FiveExit.Fork
variable {n p d k r b u i w y : ℕ}

private theorem smallOrbit (v t : ℕ) (low : v≤4) : (shortcut^[t]) v≤8 := by
  have stay : (shortcut^[t]) v≤5 ∨ (shortcut^[t]) v=8 := by
    induction t with
    | zero => rw [Function.iterate_zero_apply];omega
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact (by decide +kernel :
        ∀ x∈[0,1,2,3,4,5,8], shortcut x≤5 ∨ shortcut x=8) _ (by simp;omega)
  omega

theorem wall (odd : n%2=1) (tag : n%3^d≤1)
    (par : p%2=1) (low : 5≤w) (high : w≤5*2^i) (eq : p+w=2^i*(n+5)) :
    ¬Sender n p d := by
  let L := 2^i
  let a := p-L*n
  rw [Nat.mul_add] at eq
  change p+w=L*n+L*5 at eq
  change w≤5*L at high
  have sum : L*n+a=p := by unfold a;omega
  have base := initial odd tag (by decide : 0<8)
  by_cases below : a<2*L
  · apply base.block i _ (by change L*n≤p;omega) _ (.inl par)
    change 8*(p+1)≤L*(8*(n+1)+8)
    rw [←Nat.mul_succ,Nat.mul_left_comm L 8,Nat.mul_add L n 2]
    omega
  have bigger : 2≤L := by
    have : 0<L := Nat.two_pow_pos _
    omega
  have src := (Nat.div_add_mod n (3^d)).symm
  have shape : (L*n+a)%2=1 := by rwa [sum]
  rw [←sum]
  by_cases narrow : L=2
  · apply protect (a:=2) src shape (by omega) (by omega)
    intro v prev t
    have loop : (shortcut^[t]) v≤2 := by
      induction t with
      | zero => rw [Function.iterate_zero_apply];omega
      | succ t ih =>
        rw [Function.iterate_succ_apply',shortcut];split <;> omega
    omega
  have wide : 4≤L := by
    have h : 2 ≤ i := by
      by_contra! tiny
      unfold L at bigger narrow
      interval_cases i
      · norm_num at bigger
      exact narrow rfl
    exact Nat.pow_le_pow_right (by decide : 0<2) h
  apply protect (a:=4) src shape (by omega) (by omega)
  intro v prev t
  have := smallOrbit v t (by omega)
  have : a%2=1 := by
    have nz : i≠0 := by intro h;subst i;norm_num [L] at wide
    have dvd := dvd_mul_of_dvd_left (dvd_pow_self 2 nz) n
    change 2∣L*n at dvd
    omega
  omega

theorem guarded (mode : Mode k r b) (live : 0<r) (base : n+5=2^(3*k)*u)
    (odd : n%2=1) (tag : n%3^d≤1) (sum : y+b=3^r*(2*u)) :
    ¬Sender n y (r+d) := by
  rintro ⟨p,pos,lt,t,go,fee⟩
  by_cases enough : oddMoves p t≤r
  · rw [←go] at sum
    exact lt.not_ge (compare mode base sum enough).1
  obtain ⟨i,j,len,par,paid⟩ := odd_suffix live (by omega : r≤oddMoves p t)
  have tail : (collatzStep^[j]) ((collatzStep^[i]) p)+b=3^r*(2*u) := by
    rw [←Function.iterate_add_apply,Nat.add_comm j i,←len,go,sum]
  obtain ⟨h,w,lo,hi,eq⟩ := (compare mode base tail paid.le).2 paid
  rw [len,oddMoves_add,paid] at fee
  exact wall odd tag par lo hi eq ⟨p,pos,lt,i,rfl,by omega⟩

end CollatzMarks.MinusFive
