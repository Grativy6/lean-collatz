import CollatzMarks.Second.Prescribe
import CollatzMarks.DeepAncestors

/-! Every affordable pair of short paths is realized with
arbitrarily large originals, even in a chosen orbit component.
This concerns the side entrance. An earlier visitor is allowed. -/
namespace CollatzMarks.Second
open Entrance IntervalMap PairArrival ExitBudget Reverse
open private shift_multiple from CollatzMarks.DeepAncestors
variable {n z r s a B b c w d : ℕ}

theorem pay_line (ok : Shape r s b c a B w) (spent : Pays d b c)
    (high : 3^d≤n) (align : 3^d∣target n b c w+1) :
    Sender n (target n b c w) d := by
  obtain ⟨v,eq⟩ := align
  have pos : 0<v := by by_contra! l;rw [show v=0 by omega,mul_zero] at eq;omega
  have extra : 0<d := by
    by_contra! le
    have power := Nat.two_pow_pos (b+c+1)
    unfold Pays at spent
    rw [show d=0 by omega,pow_zero,pow_zero,one_mul] at spent
    omega
  let p := 2^d*v-1
  have live : 2≤2^d*v := (Nat.pow_le_pow_right (by decide : 0<2)
    (show 1≤d from extra)).trans (Nat.le_mul_of_pos_right _ pos)
  have init : p+1=2^d*v := by unfold p;omega
  obtain ⟨path,price⟩ := LongReturn.ones init eq
  have upper : target n b c w+1≤2^(b+c+1)*(n+2) := by
    unfold target
    have low := ok.below
    rw [show n+2=n+1+1 by omega,Nat.mul_add _ (n+1),Nat.mul_one]
    omega
  have small : 3^d*(p+1)<3^d*(n+1) := calc
    _ = 2^d*(target n b c w+1) := by rw [init,eq];ring
    _ ≤ 2^d*2^(b+c+1)*(n+2) := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ upper
    _ < _ := by
      have h := Nat.mul_le_mul_right (n+2) (show 2^d*2^(b+c+1)+1≤3^d from spent)
      rw [Nat.add_mul,one_mul,Nat.mul_add (3^d)] at h
      rw [Nat.mul_succ (3^d) n]
      omega
  have := Nat.lt_of_mul_lt_mul_left small
  exact ⟨p,by omega,by omega,_,path,price.le⟩

def Affordable (r s d : ℕ) := ∃ b c a B w, Shape r s b c a B w ∧ Pays d b c

theorem realize (pos : 0<z) (long : 2≤r) (live : 2≤s)
    (paid : Affordable r s d) (floor : ℕ) :
    ∃ n>floor, Runs n r s ∧ ¬2^(s+1)∣halfway n r+1 ∧ Meet n z ∧
      ∃ p>0, p<n ∧ Side p n r s d := by
  obtain ⟨b,c,a,B,w,shape,fee⟩ := paid
  have cop : Nat.Coprime (2^(b+c+1)) (3^d) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨t,yes⟩ := shift_multiple cop (by positivity) (2^(b+c+1)+w+1)
  obtain ⟨n,big,t0,tag,meet,rise,stop⟩ :=
    prescribed pos long (by omega : 1≤s) d t (max floor (3^d))
  have runs : Runs n r s := ⟨t0,long,live,rise⟩
  have good : 3^d∣target n b c w+1 := by
    have e : target n b c w+1 ≡ target t b c w+1 [MOD 3^d] :=
      (((tag.add_right 1).mul_left _).add_right _).add_right _
    apply Nat.modEq_zero_iff_dvd.mp
    apply e.trans
    apply Nat.modEq_zero_iff_dvd.mpr
    unfold target
    rwa [show 2^(b+c+1)*(t+1)+w+1=2^(b+c+1)+w+1+2^(b+c+1)*t by ring]
  obtain ⟨p,positive,lt,hit⟩ := pay_line shape fee (by omega) good
  exact ⟨n,by omega,runs,stop,meet,p,positive,lt,lift runs shape hit⟩

theorem family (pos : 0<z) (long : 2≤r) (live : 2≤s) (floor : ℕ) :
    Affordable r s d ↔ ∃ n>floor, Runs n r s ∧ ¬2^(s+1)∣halfway n r+1 ∧
      Meet n z ∧ ∃ p>0, p<n ∧ Side p n r s d := by
  refine ⟨fun h => realize pos long live h floor,?_⟩
  rintro ⟨n,_,runs,_,_,p,_,lt,hit⟩
  obtain ⟨b,c,a,B,w,shape,pay,_⟩ := extract runs lt hit
  exact ⟨_,_,_,_,_,shape,pay⟩

end CollatzMarks.Second
