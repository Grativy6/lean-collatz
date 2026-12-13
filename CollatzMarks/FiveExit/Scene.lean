import CollatzMarks.FiveExit.Ratio

/-! A certificate for a fixed tail applies to any starting point
whose repeated climbs end at the required affine observation. -/
namespace CollatzMarks.FiveExit
open Beyond Thin
variable {t : Cut} {n k x z u p a h : ℕ}

structure Scene (n k x z : ℕ) (t : Cut) : Prop where
  chain : Chain n (pairs k) x
  high : t.base≤k
  rem : x%16=5
  exit : 2*(115*2^t.width*z)=3^t.turns*code x+2*t.offset
  terminal : z%2=1 ∨ z%3=2
  cert : Certified t

def unit (n k : ℕ) := code n/2^(7*k+1)

theorem Scene.base (g : Scene n k x z t) :
    2^(7*k+1)*unit n k=code n := Nat.mul_div_cancel' (chain_div g.chain)

theorem Scene.origin (g : Scene n k x z t) :
    115*2^t.width*z=3^(t.bill k)*unit n k+t.offset := by
  have eq := scale g.chain
  rw [←g.base,pow_succ 2,Nat.mul_assoc,Nat.mul_left_comm (243^k)] at eq
  have norm := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) eq
  have rate : 3^(t.bill k)=243^k*3^t.turns := by rw [Cut.bill,pow_add,pow_mul];rfl
  have rel := g.exit
  rw [norm] at rel
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  rw [rel,rate]
  ring

private theorem amplify {b : ℕ} (le : b≤k)
    (r : (4*t.margin+1)*2^(H b t.width)≤8*3^(t.bill b)) :
    (4*t.margin+1)*2^(H k t.width)≤8*3^(t.bill k) := by
  induction k,le using Nat.le_induction with
  | base => exact r
  | succ k _ ih =>
    rw [show H (k+1) t.width=H k t.width+7 by unfold H;omega,show t.bill (k+1)=t.bill k+5 by unfold Cut.bill;omega,
      pow_add 2,pow_add 3,←Nat.mul_assoc,←Nat.mul_assoc 8]
    exact Nat.mul_le_mul ih (by decide)

theorem Scene.line (g : Scene n k x z t) :
    2^(H k t.width)*(115*z)=3^(t.bill k)*code n+2^(7*k+1)*t.offset := by
  calc
    _ = 2^(7*k+1)*(115*2^t.width*z) := by rw [H,pow_add];ring
    _ = _ := by rw [g.origin,Nat.mul_add,Nat.mul_left_comm,g.base]

theorem Scene.big (g : Scene n k x z t) : 8*t.margin*2^t.width<n ∧ (4*t.margin+1)*n≤8*z := by
  have size := Nat.le_of_dvd (by unfold code;omega : 0<code n) (chain_div g.chain)
  have bound := Nat.pow_le_pow_right (by decide : 0<2)
    (by have := g.high;omega : 7*t.base+1≤7*k+1)
  have low := g.cert.2.2.1
  unfold code at size
  have grow := amplify g.high g.cert.2.2.2.1
  have cmp : (4*t.margin+1)*code n≤8*(115*z) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (H k t.width))
    calc
      _ = (4*t.margin+1)*2^(H k t.width)*code n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ grow
      _ ≤ _ := by rw [Nat.mul_assoc,Nat.mul_left_comm (2^_),g.line];omega
  unfold code at cmp
  rw [Nat.mul_add (4*t.margin+1),Nat.mul_left_comm _ 115] at cmp
  omega

theorem Scene.upper (g : Scene n k x z t) :
    2^(H k t.width)*(3*z)<3^(t.bill k)*(3*(n+2)+t.extra) := by
  have hi := g.high
  have start := g.cert.2.2.2.2.1
  have limit : 3*(2^(7*k+1)*t.offset)<3^(t.bill k)*(9+115*t.extra) := by
    clear * - hi start
    induction k,hi using Nat.le_induction with
    | base => exact start
    | succ k _ ih =>
      rw [show 7*(k+1)+1=7*k+1+7 by omega,show t.bill (k+1)=t.bill k+5 by unfold Cut.bill;omega,
        pow_add 2,pow_add 3,Nat.mul_right_comm,Nat.mul_right_comm (3^_) (3^5),←Nat.mul_assoc]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (by decide : 0<2^7))
        (Nat.mul_le_mul_left _ (by decide))
  apply Nat.lt_of_mul_lt_mul_left (a:=115)
  calc
    _ = 3*(2^(H k t.width)*(115*z)) := by ring
    _ = 3*(3^(t.bill k)*code n)+3*(2^(7*k+1)*t.offset) := by rw [g.line,Nat.mul_add]
    _ < 3*(3^(t.bill k)*code n)+3^(t.bill k)*(9+115*t.extra) :=
      Nat.add_lt_add_left limit _
    _ = _ := by unfold code; ring

private theorem lower (h p : ℕ) : 3^(odds h p)*p≤2^h*(shortcut^[h]) p := by
  induction h generalizing p with
  | zero => simp [odds,shortcutProfile]
  | succ h ih =>
    have step : 3^(oddUpdate p)*p≤2*shortcut p := by
      unfold oddUpdate shortcut
      split <;> norm_num <;> omega
    rw [show odds (h+1) p=odds h (shortcut p)+oddUpdate p by rfl,pow_add,
      Function.iterate_succ_apply,pow_succ',Nat.mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ step) ?_
    rw [Nat.mul_left_comm,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (ih _)

/-- The suffix begins on an odd step. Retaining its +1 is necessary
when the terminal offset takes us beyond n+2. -/
theorem Scene.bound (g : Scene n k x z t)
    (reach : (shortcut^[h]) p=z) (price : odds h p=t.bill k) (odd : p%2=1) :
    2^(H k t.width)*(3*p+1)<2^h*(3*(n+2)+t.extra) := by
  have low : 3^(t.bill k)*(3*p+1)≤2^h*(3*z) := by
    cases h with
    | zero =>
      have small := g.cert.2.1
      have ge := g.high
      change 0=t.bill k at price
      unfold Cut.bill at price small
      omega
    | succ h =>
      have bound := lower h (shortcut p)
      rw [Function.iterate_succ_apply] at reach
      rw [reach] at bound
      change odds h (shortcut p)+oddUpdate p=t.bill k at price
      rw [oddUpdate,if_neg (by omega)] at price
      have step : 3*p+1=2*shortcut p := by rw [shortcut,if_neg (by omega)];omega
      rw [←price,pow_succ,pow_succ 2,step]
      convert Nat.mul_le_mul_left 6 bound using 1 <;> ring
  apply Nat.lt_of_mul_lt_mul_left (a:=3^(t.bill k))
  calc
    _ = 2^(H k t.width)*(3^(t.bill k)*(3*p+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ low
    _ = 2^h*(2^(H k t.width)*(3*z)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left g.upper (Nat.two_pow_pos h)
    _ = _ := by ring

theorem Scene.convert (g : Scene n k x z t) (a : ℕ) (le : t.width≤h) :
    2^(FiveExit.H k t.width)*(2^(h-t.width)*(3^(t.bill k-a)*unit n k)) =
      2^h*3^(t.bill k-a)*code n := by
  rw [←Nat.mul_assoc,←pow_add,show FiveExit.H k t.width+(h-t.width)=h+(7*k+1) by unfold FiveExit.H;omega,
    pow_add 2 h,←g.base]
  ring

theorem Scene.walk (g : Scene n k x z t) (le : t.width≤h)
    (reach : (shortcut^[h]) p=z) (cap : odds h p≤t.bill k) :
    Known t p x (odds h p) ∨
      (n<p ∧ (odds h p=t.bill k → p%2=1 → ∃ b, 2^b*n≤p ∧ 8*(p+1)≤2^b*(8*(n+1)+(8+4*t.extra)))) := by
  have tag : 115*2^t.width*z=3^(odds h p)*(3^(t.bill k-odds h p)*unit n k)+t.offset := by
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le cap,g.origin]
  rcases audit g.cert.1 g.exit le reach tag with yes|early
  · have rel := g.convert (odds h p) le
    refine .inr ⟨yes.above g.cert g.high cap rel,?_⟩
    intro eq odd
    rw [eq] at yes rel
    exact yes.inside g.cert g.high rel (g.bound reach eq odd)
  exact .inl early

end CollatzMarks.FiveExit
