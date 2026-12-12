import CollatzMarks.AfterTurn.Address

/-! The timing on the second rise can be prescribed without
fixing the eventual fate of the start. -/
namespace CollatzMarks.AfterTurn
open IntervalMap PairMap ExitBudget

variable {z d v J : ℕ}

/-- Preserve any finite ternary reading of v. Choose the turn at
the end of d odd updates, even inside a prescribed component. -/
theorem realize (pos : 0<z) (ref d e c floor : ℕ) (choice : c=1 ∨ c=3) :
    ∃ v>floor, v ≡ ref [MOD 3^e] ∧ Meet (start v) z ∧
      2^d∣exitValue v+1 ∧ peak v d%4=c-1 := by
  obtain ⟨u,gt,tri,order,meet⟩ :=
    prescribe pos (start ref) (exitValue ref) 5 4 (d+2) e (2^d*(3^d*c)) floor
  let v := ref+u
  have eq : 3^4*u+exitValue ref=exitValue v := by unfold v exitValue;ring
  rw [eq] at order
  have high : 2^d∣exitValue v+1 := Nat.modEq_zero_iff_dvd.mp
    ((order.of_dvd (pow_dvd_pow 2 (by omega : d≤d+2))).trans (dvd_mul_right ..).modEq_zero_nat)
  obtain ⟨t,h⟩ := high
  rw [h,pow_add] at order
  have info : t ≡ 3^d*c [MOD 4] := Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos d).ne' order
  have side : 3^d*t ≡ c [MOD 4] := by
    apply (info.mul_left _).trans
    rw [←Nat.mul_assoc,←mul_pow]
    simpa using ((show 3*3 ≡ 1 [MOD 4] by decide).pow d).mul_right c
  have endpt : peak v d+1=3^d*t := end_eq h
  have rem : (3^d*t)%4=c%4 := side
  have label : v ≡ ref [MOD 3^e] := Nat.add_modEq_left_iff.mpr tri
  rw [show 2^5*u+start ref=start v by unfold v start;ring] at meet
  exact ⟨v,by unfold v;omega,label,meet,⟨_,h⟩,by omega⟩

/-- In the fixed nine-step family, a non-unit can be the sole
smaller partner at first contact even with arbitrary extra time
on the partner's side. -/
theorem essential (pos : 0<z) (long : 3≤d) (cap : rightTime d≤J) (floor : ℕ) :
    ∃ v>floor, Meet (start v) z ∧
      (∀ h, Box (2*start v) (2*start v+1) h ↔ 9≤h) ∧
      Paid v d J ∧
      ∀ p<start v, ∀ i≤leftTime d, ∀ j≤J,
        (collatzStep^[i]) (start v)=(collatzStep^[j]) p →
        i=leftTime d ∧ rightTime d≤j ∧ p=offer v ∧ p%3=0 := by
  obtain ⟨v,big,zero,meet,high,side⟩ := realize pos 0 d ((J+1)/2) 1 floor (.inl rfl)
  have trits := Nat.modEq_zero_iff_dvd.mp zero
  refine ⟨v,big,meet,(pair v).clocks (by decide),
    ⟨_,(smaller v).2,_,le_rfl,_,cap,hit high side⟩,?_⟩
  intro p small i li j lj seen
  obtain ⟨_,first,price,who⟩ := only long high trits small li lj seen
  exact ⟨first,price,who,by rw [who,offer];omega⟩

theorem share {x y : ℕ} (hx : 2^d∣exitValue x+1) (hy : 2^d∣exitValue y+1)
    (sx : peak x d%2=0) (sy : peak y d%2=0) :
    start x ≡ start y [MOD 2^(d+6)] := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨w,hw⟩ := hy
  have one : peak x d+1=3^d*u := end_eq hu
  have two : peak y d+1=3^d*w := end_eq hw
  have same : 3^d*u ≡ 3^d*w [MOD 2] := by rw [Nat.ModEq];omega
  have odd : u ≡ w [MOD 2] := same.cancel_left_of_coprime
    ((by decide : Nat.Coprime 2 3).pow_right d)
  have eq : 81*x+21 ≡ 81*y+21 [MOD 2^d*2] := by
    unfold exitValue at hu hw
    change 81*x+20+1 ≡ 81*y+20+1 [MOD 2^d*2]
    rw [hu,hw];exact odd.mul_left' _
  have shift := (Nat.ModEq.add_right_cancel' 21 eq).cancel_left_of_coprime
    (show (2^d*2).Coprime 81 by rw [←pow_succ];exact (by decide : Nat.Coprime 2 81).pow_left _)
  rw [show 2^(d+6)=32*(2^d*2) by rw [pow_add];ring]
  exact (shift.mul_left' 32).add_right 7

theorem distinguish {x y : ℕ} (hx : 2^d∣exitValue x+1) (hy : 2^d∣exitValue y+1)
    (same : start x ≡ start y [MOD 2^(d+7)]) :
    peak x d%4=peak y d%4 := by
  have eq : x ≡ y [MOD 2^(d+2)] := by
    rw [show 2^(d+7)=32*2^(d+2) by rw [pow_add,pow_add];ring] at same
    exact Nat.ModEq.mul_left_cancel' (by decide : (32:ℕ)≠0)
      (Nat.ModEq.add_right_cancel' 7 same)
  have e0 := ((eq.mul_left 81).add_right 20).add_right 1
  obtain ⟨u,hu⟩ := hx
  obtain ⟨w,hw⟩ := hy
  change exitValue x+1 ≡ exitValue y+1 [MOD 2^(d+2)] at e0
  rw [hu,hw,pow_add] at e0
  have agree : u ≡ w [MOD 4] := Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos d).ne' e0
  have high := agree.mul_left (3^d)
  have one : peak x d+1=3^d*u := end_eq hu
  have two : peak y d+1=3^d*w := end_eq hw
  rw [Nat.ModEq,←one,←two] at high
  omega

/-- Optional high precision on the partner's clock can still fail
when the next binary turn goes the other way. -/
theorem both_sides (pos : 0<z) (long : 3≤d) (cap : rightTime d≤J)
    (e floor : ℕ) :
    ∃ x>floor, ∃ y>floor, x ≡ y [MOD 3^e] ∧
      start x ≡ start y [MOD 2^(d+6)] ∧
      ¬start x ≡ start y [MOD 2^(d+7)] ∧
      Meet (start x) z ∧ Meet (start y) z ∧ Paid x d J ∧ ¬Paid y d J := by
  let f := (J+1)/2+e
  obtain ⟨x,gx,tx,mx,hx,sx⟩ := realize pos 0 d f 1 floor (.inl rfl)
  obtain ⟨y,gy,ty,my,hy,sy⟩ := realize pos 0 d f 3 floor (.inr rfl)
  have t : x ≡ y [MOD 3^e] := (tx.trans ty.symm).of_dvd (pow_dvd_pow _ (Nat.le_add_left ..))
  have enough (u : ℕ) (ok : u ≡ 0 [MOD 3^f]) : 3^((J+1)/2)∣u :=
    (pow_dvd_pow 3 (Nat.le_add_right ..)).trans (Nat.modEq_zero_iff_dvd.mp ok)
  have px := (paid_iff long hx (enough _ tx)).mpr ⟨sx,cap⟩
  have py : ¬Paid y d J := fun paid => by
    have := ((paid_iff long hy (enough _ ty)).mp paid).1
    omega
  refine ⟨x,gx,y,gy,t,?_,?_,mx,my,px,py⟩
  · exact share hx hy (by omega) (by omega)
  · intro same
    have := distinguish hx hy same
    omega

end CollatzMarks.AfterTurn
