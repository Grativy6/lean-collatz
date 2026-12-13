import CollatzMarks.Second.Factor

/-! A fixed allowance bounds both run indices at a new side
entrance. It also bounds the data needed to test that entrance. -/
namespace CollatzMarks.Second
open Mirror Entrance ExitBudget
open private envelope profile_end from CollatzMarks.Window
open private ratio from CollatzMarks.Mirror.Charge
variable {r s a B b c w d e : ℕ}

theorem Shape.height (ok : Shape r s b c a B w) :
    3^r*(w+1) ≤ 2^r*2^(b+c+1) := by
  have prof := ok.2.2.2.2.2
  have h := (envelope (r+c) w).1
  rw [←profile_end,prof] at h
  have bound : B+1≤2^(b+1) := by have := ok.1.1;have := ok.2.2.1;omega
  exact h.trans ((Nat.mul_le_mul_left _ bound).trans_eq (by ring))

theorem Shape.below (ok : Shape r s b c a B w) : w<2^(b+c+1) := by
  have le := (Nat.mul_le_mul_right (w+1) (Nat.pow_le_pow_left (by decide : 2≤3) r)).trans ok.height
  exact Nat.le_of_mul_le_mul_left le (Nat.two_pow_pos _)

theorem Pays.raise (ok : Pays d b c) (le : d≤e) : Pays e b c := by
  apply Nat.lt_of_mul_lt_mul_right (a:=2^d)
  calc
    _ = 2^d*2^e*2^(b+c+1) := by ring
    _ = 2^e*(2^d*2^(b+c+1)) := by ring
    _ < 2^e*3^d := Nat.mul_lt_mul_of_pos_left ok (by positivity)
    _ ≤ _ := by rw [Nat.mul_comm (2^e),Nat.mul_comm (3^e)];exact ratio le

theorem Shape.first_bound (ok : Shape r s b c a B w) (spent : Pays d b c) :
    r+2≤d := by
  by_contra! low
  have pos := ok.2.2.2.1
  have more := spent.raise (show d≤r+1 by omega)
  have le := (Nat.mul_le_mul_left _ (show 2≤w+1 by omega)).trans ok.height
  unfold Pays at more
  rw [pow_succ 2,pow_succ 3,Nat.mul_right_comm] at more
  have p : 0<3^r := by positivity
  omega

theorem Shape.mirror_price (ok : Shape r s b c a B w) (live : 0<s) (pay : Pays d b c) :
    Possible false s (d+2) := by
  apply (price_iff ..).mpr
  obtain ⟨big,odd,hit,ct⟩ := ok.1
  refine ⟨live,by omega,a,s+(s+b),big,odd,hit,ct,?_⟩
  have low : 2^d*2^(b+1)<3^d :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) pay
  rw [show fee false=1 by rfl,one_mul,Nat.add_sub_cancel_left,pow_add 2 s]
  calc
    _ = 8*(2^d*2^(b+1))*2^s := by ring
    _ < 8*3^d*2^s := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left low (by decide))
      (by positivity)
    _ ≤ _ := by
      rw [pow_add 3 d,Nat.mul_comm 8]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))

theorem Shape.next_bound (ok : Shape r s b c a B w) (live : 0<s) (pay : Pays d b c) :
    s≤2*d+5 := by
  by_contra! large
  exact horizon (d+2) (shorten (by omega) (by omega) (ok.mirror_price live pay))

theorem small_width (pay : Pays d b c) (cap : d≤13) : b+c≤6 := by
  have price := pay.raise cap
  by_contra! bad
  have heavy := Nat.pow_le_pow_right (by decide : 0<2) (show 8≤b+c+1 by omega)
  exact (by decide : ¬2^13*2^8<3^13)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ heavy) price)

private theorem toll_five : ¬Possible false 5 15 := by
  have no := (noMirror_complete (r:=5) (h:=11) (n:=60) (by decide +kernel)).mp
    (by decide +kernel)
  rw [first_clock (r:=5) (h:=12) (a:=69) (by decide) (by decide +kernel)
    (by decide +kernel) (fun a t hit ct => no a t hit ct)]
  decide

theorem Shape.short (ok : Shape r s b c a B w) (live : 0<s)
    (pay : Pays d b c) (cap : d≤13) : s≤4 := by
  by_contra! long
  exact toll_five (shorten (by decide) long (ok.mirror_price live (pay.raise cap)))

end CollatzMarks.Second
