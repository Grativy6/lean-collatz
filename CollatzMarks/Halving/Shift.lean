import CollatzMarks.Halving.Aligned

/-! Translate the start while holding both run lengths fixed.
One unit of the translation flips the next exit bit. -/
namespace CollatzMarks.Halving
open IntervalMap PairArrival Second Entrance ExitBudget Reverse
variable {n r s m : ℕ}

theorem Stage.shift (q : Stage n r s) (j : ℕ) :
    Stage (n+2^(r+(s+2))*j) r s ∧
    peak (n+2^(r+(s+2))*j) r s=peak n r s+2*(3^(r+s)*j) := by
  let y := n+2^(r+(s+2))*j
  have t : Turn y r := add_multiple q.turn
    (dvd_mul_of_dvd_left (pow_dvd_pow 2 (show r+2≤r+(s+2) by omega)) _)
  obtain ⟨u,v,start,_,scale,odd,_,_,top,_⟩ := q.param
  let b := u+2^(s+2)*j
  let c := v+2*(3^r*j)
  have src : y+1=2^r*b := by
    unfold y b
    rw [show n+2^(r+(s+2))*j+1=n+1+2^(r+(s+2))*j by omega,start,pow_add]
    ring
  have dst : 3^r*b+1=2^(s+1)*c := by
    unfold b c
    rw [Nat.mul_add (2^(s+1)),scale,pow_succ 2 (s+1)]
    ring
  have endpt := end_eq src
  have go := (sizes t q.long).2.2.1
  have half : halfway y r+1=2^s*c := by
    rw [pow_succ',Nat.mul_assoc] at dst
    omega
  refine ⟨⟨t,q.long,q.live,⟨_,half⟩,?_⟩,?_⟩
  · change ¬2^(s+1)∣halfway y r+1
    rw [half,pow_succ,Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)]
    unfold c;omega
  have last : peak y r s+1=3^s*c := end_eq half
  rw [show 3^s*c=3^s*v+2*(3^(r+s)*j) by unfold c;rw [pow_add];ring,←top] at last
  change peak y r s=_
  omega

theorem Aligned.shift (a : Aligned n s) (j : ℕ) :
    Aligned (n+2^(s+9)*3^9*j) s ∧
    peak (n+2^(s+9)*3^9*j) 7 s=peak n 7 s+2*(3^(7+s)*(3^9*j)) := by
  have h := a.stage.shift (3^9*j)
  rw [show 7+(s+2)=s+9 by omega,←Nat.mul_assoc (2^(s+9))] at h
  have same : n+2^(s+9)*3^9*j ≡ n [MOD 3^9] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  refine ⟨⟨h.1,a.live,le_trans a.large (Nat.le_add_right ..),?_⟩,h.2⟩
  exact Eq.trans (show _%19683=n%19683 from same) a.tag

theorem Aligned.flip (a : Aligned n s) (odd : Odd m) :
    Extra (n+2^(s+9)*3^9*m) 7 s 9 ↔ ¬Extra n 7 s 9 := by
  obtain ⟨b,eq⟩ := a.shift m
  rw [b.switch,a.switch,Double,Double,eq]
  have co := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=7+s)).mul
    (((by decide : Odd (3:ℕ)).pow (n:=9)).mul odd))
  have := a.stage.pair.2.1
  omega

theorem Stage.stable {x : ℕ} (a : Stage n r s) (b : Stage x r s)
    (bits : n ≡ x [MOD 2^(r+(s+3))]) :
    Double n r s ↔ Double x r s := by
  obtain ⟨_,v,_,_,_,_,e,_,z,_⟩ := a.param
  obtain ⟨_,w,_,_,_,_,f,_,y,_⟩ := b.param
  have eq := (second_bits (i:=s+2) a.turn b.turn a.long bits).add_right 1
  rw [e,f,pow_add 2 s] at eq
  have same := (Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos s).ne' eq).mul_left (3^s)
  rw [←z,←y] at same
  have := (show peak n r s%4=peak x r s%4 from same.add_right_cancel' 1)
  unfold Double;omega

end CollatzMarks.Halving
