import CollatzMarks.FiveExit.Walk

/-! There are A odd operations and H halvings on the original
path. The required block count depends on the observation.
The count h on the incoming side is unrestricted. -/
namespace CollatzMarks.FiveExit
open Beyond
variable {t : Cut} {k a h n p u : ℕ}

def A (k : ℕ) := 5*k+2
def H (k l : ℕ) := 7*k+1+l
def Cut.bill (t : Cut) (k : ℕ) := 5*k+t.turns

def Cut.extra (t : Cut) :=
  if 2^(7*t.base+1)*t.offset<3^(t.bill t.base)*3 then 0 else 1

theorem Cut.cap (t : Cut) : t.extra≤1 := by unfold Cut.extra;split <;> decide

/-- A successful check at one block count works at all larger counts. -/
def Certified (t : Cut) : Prop :=
  t.tree t.width 0 0 0=true ∧
  t.width<t.bill t.base ∧
  115*(8*t.margin*2^t.width+1)+227≤2^(7*t.base+1) ∧
  (4*t.margin+1)*2^(H t.base t.width)≤8*3^(t.bill t.base) ∧
  3*(2^(7*t.base+1)*t.offset)<3^(t.bill t.base)*(9+115*t.extra) ∧
  t.credit*2^(H t.base t.width)*49^(t.bill t.base)<226*144^(t.bill t.base)

instance : Decidable (Certified t) := by unfold Certified;infer_instance

private theorem amplify {base : ℕ} (high : base≤k)
    (ok : t.credit*2^(H base t.width)*49^(t.bill base)<226*144^(t.bill base)) :
    t.credit*2^(H k t.width)*49^(t.bill k)<226*144^(t.bill k) := by
  induction k,high using Nat.le_induction with
  | base => exact ok
  | succ k _ ih =>
    have left : H (k+1) t.width=H k t.width+7 := by unfold H;omega
    have right : t.bill (k+1)=t.bill k+5 := by unfold Cut.bill;omega
    rw [left,right]
    calc
      _ = t.credit*2^(H k t.width)*49^(t.bill k)*(2^7*49^5) := by rw [pow_add,pow_add 49];ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by positivity : 0<2^7*49^5)
      _ ≤ 226*144^(t.bill k)*144^5 := Nat.mul_le_mul_left _ (by decide)
      _ = _ := by rw [pow_add];ring

theorem speed (ok : Certified t) (high : t.base≤k) :
    t.credit*2^(H k t.width)*49^(t.bill k)<226*144^(t.bill k) :=
  amplify high ok.2.2.2.2.2

theorem Good.tight (ok : Good t u p a h) (cert : Certified t) (high : t.base≤k) (cap : a≤t.bill k) :
    cost u p*2^(H k t.width)<226*(2^h*3^(t.bill k-a)) := by
  have pow : 49^a*144^(t.bill k-a)≤49^(t.bill k)*3^(t.bill k-a) := calc
    _ ≤ 49^a*(49*3)^(t.bill k-a) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [mul_pow,←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le cap]
  apply Nat.lt_of_mul_lt_mul_left (a:=144^(t.bill k))
  calc
    _ = (144^a*cost u p)*(2^(H k t.width)*144^(t.bill k-a)) := by
      have eq : 144^(t.bill k)=144^a*144^(t.bill k-a) := by rw [←pow_add,Nat.add_sub_of_le cap]
      rw [eq];ring
    _ ≤ _ := Nat.mul_le_mul_right _ ok.2
    _ = (t.credit*2^(H k t.width)*2^h)*(49^a*144^(t.bill k-a)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ pow
    _ = (t.credit*2^(H k t.width)*49^(t.bill k))*(2^h*3^(t.bill k-a)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (speed cert high) (by positivity : 0<2^h*3^(t.bill k-a))
    _ = _ := by ring

theorem Good.above (ok : Good t u p a h) (cert : Certified t) (high : t.base≤k) (cap : a≤t.bill k)
    (eq : 2^(H k t.width)*u=2^h*3^(t.bill k-a)*code n) : n<p := by
  let M := 2^(H k t.width)
  let N := 2^h*3^(t.bill k-a)
  obtain ⟨lo,credit⟩ := bounds ok.1
  have price : cost u p*M<226*N := ok.tight cert high cap
  have extra := Nat.mul_le_mul_right M lo
  have more : M<N := by omega
  have right := Nat.mul_le_mul_left M credit
  change M*u=N*code n at eq
  rw [eq,code,Nat.mul_add,Nat.mul_left_comm N 115,Nat.mul_add M,
    Nat.mul_left_comm M 115,Nat.mul_comm M (cost u p)] at right
  have greater : M*n<M*p := by
    have := Nat.mul_le_mul_right n more.le
    omega
  exact Nat.lt_of_mul_lt_mul_left greater

theorem Good.inside (ok : Good t u p (t.bill k) h) (cert : Certified t) (high : t.base≤k)
    (eq : 2^(H k t.width)*u=2^h*3^(t.bill k-t.bill k)*code n)
    (bound : 2^(H k t.width)*(3*p+1) < 2^h*(3*(n+2)+t.extra)) :
    ∃ b, 2^b*n≤p ∧ 8*(p+1)≤2^b*(8*(n+1)+(8+4*t.extra)) := by
  have fee := ok.tight cert high le_rfl
  rw [Nat.sub_self,pow_zero,mul_one] at fee eq
  have le := Nat.mul_le_mul_right (2^(H k t.width)) (bounds ok.1).1
  have more : H k t.width≤h := Nat.le_of_not_gt fun low => by
    have := Nat.pow_le_pow_right (by decide : 0<2) low.le
    omega
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le more
  rw [pow_add,Nat.mul_assoc] at eq
  have val := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) eq
  rw [pow_add,Nat.mul_comm (cost u p),Nat.mul_left_comm 226] at fee
  have small := Nat.lt_of_mul_lt_mul_left fee
  have floor := (bounds ok.1).2
  rw [code,Nat.mul_add,Nat.mul_left_comm _ 115] at val
  refine ⟨b,by omega,?_⟩
  rw [pow_add,Nat.mul_assoc] at bound
  have room := Nat.lt_of_mul_lt_mul_left bound
  rw [Nat.mul_add,Nat.mul_left_comm (2^b) 3,Nat.mul_add (2^b)] at room
  rw [Nat.mul_add (2^b),Nat.mul_left_comm (2^b) 8,Nat.mul_succ (2^b) n,Nat.mul_add (2^b),
    Nat.mul_left_comm (2^b) 4]
  have pos := Nat.two_pow_pos b
  unfold Cut.extra at room ⊢
  split <;> rename_i h0
  · rw [if_pos h0,Nat.mul_zero] at room
    rw [Nat.mul_zero];omega
  rw [if_neg h0,Nat.mul_one] at room
  rw [Nat.mul_one]
  rcases b with _|b
  · norm_num at room ⊢;omega
  have := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤b+1 by omega)
  omega

end CollatzMarks.FiveExit
