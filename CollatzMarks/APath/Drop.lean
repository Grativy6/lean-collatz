import CollatzMarks.APath.Prescribe
import CollatzMarks.Cluster.Clocks

/-! A deep power of three on the selected side forces a strict
improvement. The ratio can be forced independently of the depth. -/
namespace CollatzMarks.APath
open Wide Roll Origin Cluster Receiver

def width (k c : ℕ) := 4*(k+c)+12
def factor (k : ℕ) := if k%2=0 then 2 else 8
def targetRow (k c : ℕ) := (3^width k c-1)/factor k

private theorem power (k : ℕ) : 3^(4*k+12)%8=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4*(k+1)+12=4*k+12+4 by omega,pow_add,Nat.mul_mod,ih]
    decide

theorem target_eq (k c : ℕ) : factor k*targetRow k c+1=3^width k c := by
  have mod : 3^width k c%8=1 := power _
  have pos : 0<(3:ℕ)^width k c := by positivity
  unfold targetRow factor
  split <;> omega

theorem target_lane (k c : ℕ) : targetRow k c%3=1 := by
  have h := target_eq k c
  have div : 3∣3^width k c := dvd_pow_self _ (by unfold width;omega)
  unfold factor at h
  split at h <;> omega

private theorem budget (d : ℕ) :
    2^(4*d+12)*(81*5^d) < 3^(4*d+12) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show 4*(d+1)+12=4*d+12+4 by omega,pow_add 2 _ 4,pow_add 3 _ 4,pow_succ 5]
    rw [show 2^(4*d+12)*2^4*(81*(5^d*5))=80*(2^(4*d+12)*(81*5^d)) by ring]
    norm_num
    omega

def aim (k m : ℕ) := if k%2=0 then (3*m+1)/2 else 27*parent m+20

theorem last_price {m : ℕ} (bits : m%8=7) (lane : m%3=1) (k : ℕ) :
    priceAt (0+(k+1)) (parent m) = best (aim k m) := by
  unfold priceAt aim
  have eq : right (parent m)=2*m := by unfold right parent;omega
  rw [eq,(even_start m).2,shortcut,if_neg (by omega : m%2≠0)]
  split_ifs <;> first | rfl | omega

private theorem cheap {k c n w : ℕ} (pos : 0<n)
    (enough : 3^(width k c+1)∣4*w+1) (upper : 4*w+1≤81*(5^k*n)) :
    5^c*(best w+1)<n := by
  let l := width k c
  obtain ⟨u,h⟩ := enough
  rw [pow_succ,Nat.mul_assoc] at h
  have hu : 0<u := by
    by_contra! no
    rw [show u=0 by omega,Nat.mul_zero] at h
    omega
  let y := 2^l*(3*u)-1
  have yv : y+1=2^l*(3*u) := Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
  have un : y%3≠0 := by rw [Nat.mul_left_comm] at yv;omega
  have eq : jump y=w := by
    apply ((ticket y w (2*l)).mpr ?_).1
    refine ⟨3*u,?_,?_⟩
    · rw [show 2*l/2=l by omega,show 2*l%2=0 by omega,Nat.add_zero]
      exact h
    · rw [show 2*l/2=l by omega];exact yv
  have le := (best_unit eq un).2
  suffices 5^c*(y+1)<n from lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) this
  apply lt_of_mul_lt_mul_left' (a:=3^l)
  calc
    _ = 2^l * (4*w+1) * 5^c := by rw [yv,h];unfold l;ring
    _ ≤ 2^l * (81*(5^k*n)) * 5^c :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ upper)
    _ = 2^l * (81*5^(k+c))*n := by rw [pow_add];ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (budget (k+c)) pos

theorem final_drop {k c n m : ℕ} (pos : 0<n) (bits : m%8=7)
    (same : m ≡ targetRow k c [MOD 3^width k c]) (hi : m≤5^k*n) :
    m%3=1 ∧ 5^c*(best (aim k m)+1)<n := by
  have eq := (same.mul_left (factor k)).add_right 1
  rw [target_eq] at eq
  have dv : 3^width k c ∣ factor k*m+1 :=
    Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have lane : m%3=1 :=
    (show m%3=targetRow k c%3 from
      same.of_dvd (dvd_pow_self _ (by unfold width;omega))).trans (target_lane ..)
  refine ⟨lane,cheap (k:=k) pos ?_ ?_⟩
  · have raw := Nat.mul_dvd_mul (dvd_refl 3) dv
    rw [pow_succ']
    unfold aim parent
    unfold factor at raw
    split_ifs at raw ⊢
    · rwa [show 4*((3*m+1)/2)+1=3*(2*m+1) by omega]
    · rw [show 4*(27*((2*m-2)/3)+20)+1=3*(3*(8*m+1)) by omega,Nat.mul_left_comm]
      exact dvd_mul_of_dvd_right raw _
  · unfold aim parent;split <;> omega

end CollatzMarks.APath
