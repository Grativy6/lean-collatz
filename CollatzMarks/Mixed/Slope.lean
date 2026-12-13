import CollatzMarks.Mixed.Frequent

/-! A slope comparison whose size threshold depends only on the
surplus, even for arbitrarily long initial rises. -/
namespace CollatzMarks.Entrance
open Thin Mirror
open private count_le from CollatzMarks.Window
variable {k y p n d m a c b s : ℕ}

/-- Among words with a given number of halvings without an odd
step, putting those halvings first gives the upper bound. -/
theorem rearrange (s p : ℕ) :
    2^s*((shortcut^[s]) p+1) ≤ 3^(odds s p)*(p+2^(s-odds s p)) := by
  induction s generalizing p with
  | zero => simp [odds,shortcutProfile]
  | succ s ih =>
    have prior := ih (shortcut p)
    have eq : odds (s+1) p=odds s (shortcut p)+oddUpdate p := rfl
    rw [Function.iterate_succ_apply,eq,pow_succ',Nat.mul_assoc]
    apply (Nat.mul_le_mul_left 2 prior).trans
    by_cases even : p%2=0
    · rw [oddUpdate,if_pos even,Nat.add_zero,Nat.mul_left_comm 2]
      apply Nat.mul_le_mul_left
      have le : odds s (shortcut p)≤s := count_le ..
      rw [show s+1-odds s (shortcut p)=s-odds s (shortcut p)+1 by omega,pow_succ']
      have half : 2*shortcut p=p := by rw [shortcut,if_pos even];omega
      omega
    rw [oddUpdate,if_neg even,Nat.add_sub_add_right,pow_succ,Nat.mul_left_comm 2,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have next : 2*shortcut p=3*p+1 := by rw [shortcut,if_neg even];omega
    have := Nat.two_pow_pos (s-odds s (shortcut p))
    omega

private theorem digits {e l E G : ℕ} (more : 0<e) (evens : E=2^l)
    (price : G=3^e) (pos : 0<c) (large : 6^e≤k) (small : p<k)
    (cost : c*2^e*E*(k+1)≤G*(p+E)) : c*2^e*E<G := by
  have ge : G≤k := price.le.trans ((Nat.pow_le_pow_left (by decide : 3≤6) _).trans large)
  have twice : 2≤c*2^e :=
    (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤e from more)).trans
      (Nat.le_mul_of_pos_left _ pos)
  have main : c*2^e*E*k≤G*(p+E) :=
    (Nat.mul_le_mul_left _ (Nat.le_succ k)).trans cost
  have kp : 0<k := by omega
  have eSmall : E≤k := by
    by_contra! far
    have bad : 2*E*k<2*E*k := calc
      _ ≤ c*2^e*E*k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ twice)
      _ ≤ _ := main
      _ ≤ k*(p+E) := Nat.mul_le_mul_right _ ge
      _ < k*(2*E) := Nat.mul_lt_mul_of_pos_left (by omega) kp
      _ = _ := Nat.mul_comm ..
    exact bad.false
  have close : E≤2^e := by
    by_contra! far
    have jump : e<l := Nat.lt_of_not_ge fun h => far.not_ge
      (evens.le.trans (Nat.pow_le_pow_right (by decide) h))
    have huge : 2*2^e≤E := by
      rw [←pow_succ',evens];exact Nat.pow_le_pow_right (by decide) jump
    have bad : G*(2*k)<G*(2*k) := calc
      _ = 2*G*k := by ring
      _ ≤ 2*4^e*k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (price.le.trans (Nat.pow_le_pow_left (by decide) _)))
      _ = 2^e*(2*2^e)*k := by rw [show (4:ℕ)=2*2 by rfl,mul_pow];ring
      _ ≤ c*2^e*E*k := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ pos) huge)
      _ ≤ _ := main
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by rw [price];positivity)
    exact bad.false
  by_contra! lost
  have strict : G+1≤c*2^e*E := by
    have even : 2∣c*2^e*E :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ more.ne') _) _
    have odd : G%2=1 := by rw [price];exact Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
    omega
  have bill : G*E≤k := calc
    _ ≤ 3^e*2^e := Nat.mul_le_mul price.le close
    _ = 6^e := by rw [←mul_pow,show (3:ℕ)*2=6 by rfl]
    _ ≤ _ := large
  have wrong := (Nat.mul_le_mul_right (k+1) strict).trans cost
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_succ,Nat.mul_add] at wrong
  have := Nat.mul_le_mul_left G small.le
  omega

open private ratio from CollatzMarks.Mirror.Charge

/-- The actual incoming time is arbitrary. At or above the threshold,
a smaller partner must win the strict slope test. -/
theorem advantage (pos : 0<c) (height : 2^m*(y+1)=3^m*(c*(k+1)))
    (large : 6^d≤k) (small : p<k) (hit : (shortcut^[s]) p=y)
    (cost : odds s p≤m+d) : 3^m*c*2^s<2^m*3^(odds s p) := by
  let a := odds s p
  let E := 2^(s-a)
  have split : 2^s=2^a*E := by
    have ha : a≤s := count_le ..
    unfold E;rw [←pow_add,Nat.add_sub_of_le ha]
  have step := rearrange s p
  rw [hit] at step
  change 2^s*(y+1)≤3^a*(p+E) at step
  have key : 2^a*3^m*(c*E*(k+1)) ≤ 3^a*2^m*(p+E) := calc
    _ = 2^a*E*(3^m*(c*(k+1))) := by ring
    _ = 2^m*(2^s*(y+1)) := by rw [←height,split];ring
    _ ≤ _ := by rw [Nat.mul_comm (3^a),Nat.mul_assoc];exact Nat.mul_le_mul_left _ step
  have more : m<a := by
    by_contra! le
    have small' := Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right _ (ratio le)).trans key) (by positivity : 0<3^a*2^m)
    have cmp : k+E≤c*E*(k+1) := by
      have one : 0<E := Nat.two_pow_pos _
      rw [Nat.mul_succ]
      exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.mul_pos pos one))
        (Nat.le_mul_of_pos_left _ pos)
    exact small.not_ge (Nat.le_of_add_le_add_right (cmp.trans small'))
  let e := a-m
  have add : a=m+e := by unfold e;omega
  have need : c*2^e*E*(k+1) ≤ 3^e*(p+E) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^m*3^m)
    calc
      _ = 2^a*3^m*(c*E*(k+1)) := by rw [add,pow_add];ring
      _ ≤ _ := key
      _ = _ := by rw [add,pow_add];ring
  have eBig : 6^e≤k := (Nat.pow_le_pow_right (by decide : 0<6)
    (show e≤d by unfold e a;omega)).trans large
  have strict := digits (show 0<e by unfold e;omega) (show E=2^(s-a) from rfl) rfl pos eBig small need
  change 3^m*c*2^s < 2^m*3^a
  calc
    _ = 2^m*3^m*(c*2^e*E) := by rw [split,add,pow_add];ring
    _ < 2^m*3^m*3^e := Nat.mul_lt_mul_of_pos_left strict (by positivity)
    _ = _ := by rw [add,pow_add];ring

end CollatzMarks.Entrance
