import CollatzMarks.First158.Balance

/-! For a proposed terminal offset c and j odd updates in
the last 78 shortcuts, the low 78 bits of their input are
forced by 3^j (x+c) = 1 modulo 2^78. Test those bits directly. -/
namespace CollatzMarks.First158
open Thin
open private profile_shift from CollatzMarks.Window
variable {x a j v y c : ℕ}

def modulus := (2:ℕ)^78
def inv := (2*modulus+1)/3

def prior (j c : ℕ) := (inv^j%modulus + modulus-c)%modulus

theorem address (eq : 3^j*(x+c)=2^78*y+1) (small : c<modulus) :
    x%modulus=prior j c := by
  have one : 3^j*(x+c) ≡ 1 [MOD modulus] := by
    rw [eq]
    exact Nat.add_modEq_right_iff.mpr (dvd_mul_right ..)
  have power : 3^j*inv^j ≡ 1 [MOD modulus] := by
    rw [←mul_pow]
    simpa only [one_pow] using (by decide +kernel : 3*inv ≡ 1 [MOD modulus]).pow j
  have same := (one.trans power.symm).cancel_left_of_coprime
    ((by decide : Nat.Coprime modulus 3).pow_right j)
  have pr : inv^j ≡ inv^j%modulus+modulus [MOD modulus] := by
    unfold Nat.ModEq;rw [Nat.add_mod_right,Nat.mod_mod]
  have base : inv^j%modulus+modulus=inv^j%modulus+modulus-c+c := by omega
  have h := same.trans pr
  rw [base] at h
  exact h.add_right_cancel' _

theorem read (eq : 3^j*(x+c)=2^78*y+1) (small : c<modulus) :
    odds 78 (prior j c)=odds 78 x := by
  rw [←address eq small]
  have h := profile_shift 78 (x/modulus) (x%modulus)
  rw [show 2^78*(x/modulus)+x%modulus=x from Nat.div_add_mod x modulus] at h
  unfold odds
  conv_rhs => rw [h]

def good (a v : ℕ) :=
  let m := mirror v a
  let j := 158-m.1
  decide (m.2≤1 ∨ odds 78 (prior j m.2)≠j)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem small_set :
    ∀ a∈List.range 65, ∀ v∈List.range 6, good a (160+v)=true := by decide +kernel

theorem no_small (profile : mirror v a=(158-j,c)) (hit : 3^j*(x+c)=2^78*y+1)
    (price : odds 78 x=j) (live : 2≤c) (small : c<modulus) (cap : j≤78)
    (lo : 160≤v) (hi : v≤165) (low : a≤64) : False := by
  have h := small_set a (List.mem_range.mpr (by omega)) (v-160) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo,good,profile] at h
  dsimp only at h
  rw [show 158-(158-j)=j by omega,read hit small,price] at h
  have := of_decide_eq_true h
  omega

end CollatzMarks.First158
