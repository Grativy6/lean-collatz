import CollatzMarks.FiveExit.Walk

/-! There are A odd operations and H halvings on the original
path. The required block count depends on the observation.
The count h on the incoming side is unrestricted. -/
namespace CollatzMarks.FiveExit
open Beyond
variable {l k a h n p u : ℕ}

def A (k : ℕ) := 5*k+2
def H (k l : ℕ) := 7*k+1+l

def Depth (l k : ℕ) := (l=4 ∧ 3≤k) ∨ (l=6 ∧ 5≤k) ∨ (l=9 ∧ 9≤k) ∨ (l=8 ∧ 9≤k) ∨ (l=10 ∧ 10≤k)

theorem Depth.allowed (high : Depth l k) : Allowed l := by unfold Depth at high;unfold Allowed;omega
theorem Depth.min (high : Depth l k) : 3≤k := by unfold Depth at high;omega

private theorem amplify {base : ℕ} (high : base≤k)
    (ok : credit l*2^(H base l)*49^(A base)<226*144^(A base)) :
    credit l*2^(H k l)*49^(A k)<226*144^(A k) := by
  induction k,high using Nat.le_induction with
  | base => exact ok
  | succ k _ ih =>
    have left : H (k+1) l=H k l+7 := by unfold H;omega
    have right : A (k+1)=A k+5 := by unfold A;omega
    rw [left,right]
    calc
      _ = credit l*2^(H k l)*49^(A k)*(2^7*49^5) := by rw [pow_add,pow_add 49];ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by positivity : 0<2^7*49^5)
      _ ≤ 226*144^(A k)*144^5 := Nat.mul_le_mul_left _ (by decide)
      _ = _ := by rw [pow_add];ring

theorem speed (high : Depth l k) :
    credit l*2^(H k l)*49^(A k)<226*144^(A k) := by
  rcases high with ⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩ <;> exact amplify a (by decide +kernel)

theorem Good.tight (ok : Good l u p a h) (high : Depth l k) (cap : a≤A k) :
    cost u p*2^(H k l)<226*(2^h*3^(A k-a)) := by
  have pow : 49^a*144^(A k-a)≤49^(A k)*3^(A k-a) := calc
    _ ≤ 49^a*(49*3)^(A k-a) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [mul_pow,←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le cap]
  apply Nat.lt_of_mul_lt_mul_left (a:=144^(A k))
  calc
    _ = (144^a*cost u p)*(2^(H k l)*144^(A k-a)) := by
      have eq : 144^(A k)=144^a*144^(A k-a) := by rw [←pow_add,Nat.add_sub_of_le cap]
      rw [eq];ring
    _ ≤ _ := Nat.mul_le_mul_right _ ok.2
    _ = (credit l*2^(H k l)*2^h)*(49^a*144^(A k-a)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ pow
    _ = (credit l*2^(H k l)*49^(A k))*(2^h*3^(A k-a)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (speed high) (by positivity : 0<2^h*3^(A k-a))
    _ = _ := by ring

theorem Good.above (ok : Good l u p a h) (high : Depth l k) (cap : a≤A k)
    (eq : 2^(H k l)*u=2^h*3^(A k-a)*code n) : n<p := by
  let M := 2^(H k l)
  let N := 2^h*3^(A k-a)
  obtain ⟨lo,credit⟩ := bounds ok.1
  have price : cost u p*M<226*N := ok.tight high cap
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

theorem Good.inside (ok : Good l u p (A k) h) (high : Depth l k)
    (eq : 2^(H k l)*u=2^h*3^(A k-A k)*code n)
    (bound : 2^(H k l)*p < 2^h*(n+2)) :
    ∃ b, 2^b*n≤p ∧ p+1≤2^b*(n+2) := by
  have fee := ok.tight high le_rfl
  rw [Nat.sub_self,pow_zero,mul_one] at fee eq
  have le := Nat.mul_le_mul_right (2^(H k l)) (bounds ok.1).1
  have more : H k l≤h := Nat.le_of_not_gt fun low => by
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
  exact Nat.lt_of_mul_lt_mul_left bound

end CollatzMarks.FiveExit
