import CollatzMarks.Beyond.Pairs

/-! The paired climb on the visitor changes the two lengths
from 4,1 to 3,2. Both blocks have five odd steps and seven
halvings. Different constant terms determine their starting points. -/
namespace CollatzMarks.Beyond
open Entrance Reverse
variable {n p t x v : ℕ}

def partner (n : ℕ) := (177147*n-222485)/262144
def alt (p : ℕ) := 115*p+251

theorem route (h : 2^18∣code n) :
    0<partner n ∧ partner n<n ∧ 2^18*alt (partner n)=3^11*code n := by
  have big : 262144≤115*n+227 := Nat.le_of_dvd (by omega) h
  let y := 177147*n-222485
  have paid : y+222485=177147*n := Nat.sub_add_cancel (by omega)
  have eq : 115*y+262144*251=3^11*code n := by unfold code;omega
  have paid' : 262144∣y := by
    apply (by decide : Nat.Coprime 262144 115).dvd_of_dvd_mul_left
    exact (Nat.dvd_add_left (dvd_mul_right 262144 251)).mp
      (eq.symm ▸ (dvd_mul_of_dvd_right h (3^11)))
  have mul : 262144*partner n=y := Nat.mul_div_cancel' paid'
  have scale : 2^18*alt (partner n)=3^11*code n := by
    rw [alt,show (2:ℕ)^18=262144 by decide,Nat.mul_add,
      Nat.mul_left_comm 262144 115,mul,eq]
  exact ⟨by omega,by omega,scale⟩

theorem visit_block (tag : 128∣alt p) :
    128*alt ((collatzStep^[12]) p)=243*alt p ∧ oddMoves p 12=5 := by
  have step : p%128=39 := by
    have cop : Nat.Coprime 128 115 := by decide
    have eq : alt p ≡ alt 39 [MOD 128] := (Nat.modEq_zero_iff_dvd.mpr tag).trans
      (Nat.modEq_zero_iff_dvd.mpr (by decide : 128∣alt 39)).symm
    exact (eq.add_right_cancel' 251).cancel_left_of_coprime cop
  have part := path (s:=7) (x:=39) (a:=5) (y:=76) (by decide +kernel) (p/128)
  have src : 2^7*(p/128)+39=p := by omega
  rw [src] at part
  obtain ⟨hit,cost⟩ := part
  change (collatzStep^[12]) p=243*(p/128)+76 at hit
  refine ⟨?_,cost⟩
  rw [hit,alt,alt]
  omega

theorem visitor (tag : 2^(7*t)∣alt p) :
    2^(7*t)*alt ((collatzStep^[12*t]) p)=243^t*alt p ∧ oddMoves p (12*t)=5*t := by
  induction t generalizing p with
  | zero => exact ⟨by simp,rfl⟩
  | succ t ih =>
    rw [Nat.mul_succ,pow_add,show (2:ℕ)^7=128 by decide] at tag
    obtain ⟨v,eq⟩ := visit_block ((dvd_mul_left 128 _).trans tag)
    have next : 2^(7*t)∣alt ((collatzStep^[12]) p) := by
      obtain ⟨j,base⟩ := tag
      rw [base] at v
      exact ⟨243*j,Nat.eq_of_mul_eq_mul_left (by decide : 0<128) (v.trans (by ring))⟩
    obtain ⟨go,fee⟩ := ih next
    rw [show 12*(t+1)=12+12*t by omega,oddMoves_add,eq,fee,Nat.add_comm 12,
      Function.iterate_add_apply,Nat.mul_succ 7,pow_add,show (2:ℕ)^7=128 by decide]
    refine ⟨?_,by omega⟩
    rw [Nat.mul_right_comm,go,Nat.mul_assoc,Nat.mul_comm _ 128,v,pow_succ 243,Nat.mul_assoc]

end CollatzMarks.Beyond
