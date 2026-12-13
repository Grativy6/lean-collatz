import CollatzMarks.FiveExit.Ratio

/-! The three observation times satisfy 2^(l+1) z = 9 x + 19. At most nine final shortcuts expose the
constant 71 in its scaled coordinate. -/
namespace CollatzMarks.FiveExit
open Beyond Thin
variable {l n k x z u p a h : ℕ}

structure Scene (n k x z l : ℕ) : Prop where
  chain : Chain n (pairs k) x
  high : Depth l k
  exit : 2*2^l*z=9*x+19
  terminal : z%2=1 ∨ z%3=2

def unit (n k : ℕ) := code n/2^(7*k+1)

theorem Scene.base (g : Scene n k x z l) :
    2^(7*k+1)*unit n k=code n := Nat.mul_div_cancel' (chain_div g.chain)

theorem Scene.origin (g : Scene n k x z l) :
    115*2^l*z=3^(A k)*unit n k+71 := by
  have eq := scale g.chain
  rw [←g.base,pow_succ 2,Nat.mul_assoc,Nat.mul_left_comm (243^k)] at eq
  have norm := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) eq
  rw [code,Nat.mul_left_comm (243^k) 2] at norm
  have rate : 3^(A k)=243^k*9 := by rw [A,pow_add,pow_mul];rfl
  rw [rate,Nat.mul_assoc (243^k),Nat.mul_left_comm (243^k) 9]
  have rel := g.exit
  rw [Nat.mul_assoc] at rel ⊢
  clear * - rel norm
  omega

def margin (l : ℕ) := if l=8 then 8 else if 9≤l then 4 else 3

private theorem amplify {b : ℕ} (le : b≤k)
    (r : (4*margin l+1)*2^(H b l)≤8*3^(A b)) :
    (4*margin l+1)*2^(H k l)≤8*3^(A k) := by
  induction k,le using Nat.le_induction with
  | base => exact r
  | succ k _ ih =>
    rw [show H (k+1) l=H k l+7 by unfold H;omega,show A (k+1)=A k+5 by unfold A;omega,
      pow_add 2,pow_add 3,←Nat.mul_assoc,←Nat.mul_assoc 8]
    exact Nat.mul_le_mul ih (by decide)

theorem Scene.line (g : Scene n k x z l) :
    2^(H k l)*(115*z)=3^(A k)*code n+2^(7*k+1)*71 := by
  calc
    _ = 2^(7*k+1)*(115*2^l*z) := by rw [H,pow_add];ring
    _ = _ := by rw [g.origin,Nat.mul_add,Nat.mul_left_comm,g.base]

theorem Scene.big (g : Scene n k x z l) : 16384≤n ∧ (4*margin l+1)*n≤8*z := by
  have hi := g.high.min
  have size := Nat.le_of_dvd (by unfold code;omega : 0<code n) (chain_div g.chain)
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 22≤7*k+1)
  unfold code at size
  have grow : (4*margin l+1)*2^(H k l)≤8*3^(A k) := by
    rcases g.high with ⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩ <;> exact amplify a (by decide)
  have cmp : (4*margin l+1)*code n≤8*(115*z) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (H k l))
    calc
      _ = (4*margin l+1)*2^(H k l)*code n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ grow
      _ ≤ _ := by rw [Nat.mul_assoc,Nat.mul_left_comm (2^_),g.line];omega
  unfold code at cmp
  rcases g.high.allowed with rfl|rfl|rfl|rfl|rfl <;> norm_num [margin] at cmp ⊢ <;> omega

theorem Scene.upper (g : Scene n k x z l) : 2^(H k l)*z<3^(A k)*(n+2) := by
  have hi := g.high.min
  have limit : 2^(7*k+1)*71<3^(A k)*3 := by
    clear * - hi
    induction k,hi using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      rw [show 7*(k+1)+1=7*k+1+7 by omega,show A (k+1)=A k+5 by unfold A;omega,
        pow_add 2,pow_add 3,Nat.mul_right_comm,Nat.mul_right_comm (3^_) (3^5)]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (by decide : 0<2^7))
        (Nat.mul_le_mul_left _ (by decide))
  apply Nat.lt_of_mul_lt_mul_left (a:=115)
  rw [Nat.mul_left_comm,g.line,code,Nat.mul_left_comm 115,Nat.mul_add (3^_),Nat.mul_add 115,
    Nat.mul_add (3^_) (115*n)]
  omega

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

theorem Scene.bound (g : Scene n k x z l)
    (reach : (shortcut^[h]) p=z) (price : odds h p=A k) :
    2^(H k l)*p<2^h*(n+2) := by
  have low := lower h p
  rw [price,reach] at low
  apply Nat.lt_of_mul_lt_mul_left (a:=3^(A k))
  calc
    _ = 2^(H k l)*(3^(A k)*p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ low
    _ = 2^h*(2^(H k l)*z) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left g.upper (Nat.two_pow_pos h)
    _ = _ := by ring

theorem Scene.convert (g : Scene n k x z l) (a : ℕ) (le : l≤h) :
    2^(FiveExit.H k l)*(2^(h-l)*(3^(A k-a)*unit n k)) =
      2^h*3^(A k-a)*code n := by
  rw [←Nat.mul_assoc,←pow_add,show FiveExit.H k l+(h-l)=h+(7*k+1) by unfold FiveExit.H;omega,
    pow_add 2 h,←g.base]
  ring

theorem Scene.walk (g : Scene n k x z l) (le : l≤h)
    (reach : (shortcut^[h]) p=z) (cap : odds h p≤A k) :
    Known p x (odds h p) ∨
      (n<p ∧ (odds h p=A k → ∃ b, 2^b*n≤p ∧ p+1≤2^b*(n+2))) := by
  have tag : 115*2^l*z=3^(odds h p)*(3^(A k-odds h p)*unit n k)+71 := by
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le cap,g.origin]
  rcases audit g.high.allowed g.exit le reach tag with yes|early
  · have rel := g.convert (odds h p) le
    refine .inr ⟨yes.above g.high cap rel,?_⟩
    intro eq
    rw [eq] at yes rel
    exact yes.inside g.high rel (g.bound reach eq)
  exact .inl early

end CollatzMarks.FiveExit
