import CollatzMarks.Mirror.At53.Census

/-! In the original's first 32 ordinary steps, simultaneous advancement
leaves no partner at a surplus of at most 37 odd operations. Compare at
the common odd observation z instead of testing all 33 times separately. -/
namespace CollatzMarks.ExitBudget
open Mirror Mirror.Seventeen Reverse
open private budget_growth weight_le from CollatzMarks.MovingWindow
open private ratio from CollatzMarks.Mirror.Charge

def z0 : ℕ := 14832385074704719464857
def z (j : ℕ) := z0+2*3^47*j

theorem shape (j : ℕ) :
    (collatzStep^[32]) (source j)=z j ∧ 2^16*(z j+1)=3^16*(source j+1) ∧ (z j)%2=1 := by
  have long : 2^16∣source j+1 := by
    rw [given]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by decide : 16≤17)) _) _
  have eq := row long
  change 2^16*((collatzStep^[32]) (source j)+1)=3^16*(source j+1) at eq
  rw [line] at eq ⊢
  norm_num [z,z0] at eq ⊢
  omega

private theorem prior {p t k j : ℕ} (lt : p<source j)
    (go : (collatzStep^[t]) p=z j) (ct : oddMoves p t=k) : 16<k := by
  by_contra! low
  have h := budget_growth (by omega : oddMoves p t≤16)
  rw [go,weight,if_neg (by have := (shape j).2.2;omega),(shape j).2.1] at h
  have := (Nat.le_of_mul_le_mul_left h (by decide)).trans (weight_le p)
  omega

/-- Exclude a whole interval of odd counts by one height comparison and
one inverse test at the least count. The slope keeps d ternary digits. -/
theorem zone {p t k j lo hi e d base : ℕ} (lt : p<source j)
    (go : (collatzStep^[t]) p=(base+2*3^d*j)) (ct : oddMoves p t=k)
    (floor : 0<lo) (under : lo≤d) (a : lo≤k) (b : k≤hi)
    (limit : 3^hi*source j<2^(hi+e+1)*((base+2*3^d*j)-2*2^hi))
    (none : possible (2*lo+e) base lo=false) : False := by
  have bound : 3^k*p<2^(k+e+1)*((base+2*3^d*j)-2*2^k) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2^hi)
    calc
      _ = 3^k*2^hi*p := by ring
      _ ≤ 2^k*3^hi*source j := Nat.mul_le_mul (ratio b) lt.le
      _ = 2^k*(3^hi*source j) := by ring
      _ < 2^k*(2^(hi+e+1)*((base+2*3^d*j)-2*2^hi)) := Nat.mul_lt_mul_of_pos_left limit (by positivity)
      _ ≤ 2^k*(2^(hi+e+1)*((base+2*3^d*j)-2*2^k)) := by
        have := Nat.pow_le_pow_right (by decide : 0<2) b
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by rw [pow_succ,pow_add,pow_succ (2:ℕ) (k+e),pow_add 2 k];ring
  have cap : t≤2*k+e := by
    apply Alternates.early go ct
    convert Nat.mul_lt_mul_of_pos_left bound (Nat.two_pow_pos k) using 1
    · rw [show (6:ℕ)=2*3 by decide,mul_pow];ring
    · rw [←Nat.mul_assoc,←pow_add,show k+(k+e+1)=2*k+e+1 by omega]
  obtain ⟨i,l,split,odd,last⟩ := odd_suffix floor (by omega : lo≤oddMoves p t)
  rw [split,oddMoves_add,last] at ct
  have sp := Alternates.spacing_end odd (rfl : oddMoves p i=oddMoves p i)
  rw [split,Nat.add_comm,Function.iterate_add_apply] at go
  have same : (collatzStep^[l]) ((collatzStep^[i]) p) ≡ base [MOD 2*3^lo] := by
    rw [go]
    exact Nat.add_modEq_left_iff.mpr
      (dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ (pow_dvd_pow 3 under)) _)
  have yes := passes (by omega : l≤2*lo+e) last same
  rw [none] at yes
  contradiction

set_option maxRecDepth 18000
set_option maxHeartbeats 13000000
set_option Elab.async false

private theorem stop17 : possible (2*17+0) z0 17=false := by decide +kernel
private theorem stop18 : possible (2*18+1) z0 18=false := by decide +kernel
private theorem stop20 : possible (2*20+3) z0 20=false := by decide +kernel
private theorem stop23 : possible (2*23+5) z0 23=false := by decide +kernel
private theorem stop27 : possible (2*27+9) z0 27=false := by decide +kernel
private theorem stop34 : possible (2*34+12) z0 34=false := by decide +kernel
private theorem stop39 : possible (2*39+15) z0 39=false := by decide +kernel
private theorem stop44 : possible (2*44+18) z0 44=false := by decide +kernel
private theorem stop47 : possible (2*47+21) z0 47=false := by decide +kernel
theorem no_earlier {j p t : ℕ} (small : p<source j)
    (hit : (collatzStep^[t]) p=z j) (price : oddMoves p t≤53) : False := by
  have start := prior small hit rfl
  by_cases h17 : oddMoves p t≤17
  · exact zone (base:=z0) (d:=47) (lo:=17) (hi:=17) (e:=0) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [z0];omega) stop17
  by_cases h19 : oddMoves p t≤19
  · exact zone (base:=z0) (d:=47) (lo:=18) (hi:=19) (e:=1) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [z0];omega) stop18
  by_cases h22 : oddMoves p t≤22
  · exact zone (base:=z0) (d:=47) (lo:=20) (hi:=22) (e:=3) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [z0];omega) stop20
  by_cases h26 : oddMoves p t≤26
  · exact zone (base:=z0) (d:=47) (lo:=23) (hi:=26) (e:=5) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [z0];omega) stop23
  by_cases h33 : oddMoves p t≤33
  · exact zone (base:=z0) (d:=47) (lo:=27) (hi:=33) (e:=9) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [z0];omega) stop27
  by_cases h38 : oddMoves p t≤38
  · exact zone (base:=z0) (d:=47) (lo:=34) (hi:=38) (e:=12) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [z0];omega) stop34
  by_cases h43 : oddMoves p t≤43
  · exact zone (base:=z0) (d:=47) (lo:=39) (hi:=43) (e:=15) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [z0];omega) stop39
  by_cases h48 : oddMoves p t≤48
  · exact zone (base:=z0) (d:=47) (lo:=44) (hi:=48) (e:=18) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [z0];omega) stop44
  exact zone (base:=z0) (d:=47) (lo:=47) (hi:=53) (e:=21) small hit rfl (by decide) (by decide)
      (by omega) (by omega) (by rw [line];norm_num [z0];omega) stop47
end CollatzMarks.ExitBudget
