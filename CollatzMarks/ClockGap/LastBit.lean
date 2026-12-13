import CollatzMarks.ClockGap.Release

/-! One bit is necessary and sufficient after the drop length
has been fixed. Failure here concerns this clock relation only. -/
namespace CollatzMarks.ClockGap
open Side
open Reverse (oddMoves)
variable {t r s i n p v k : ℕ}

private theorem prior_even (before : (collatzStep^[i]) n=2*v)
    (yes : fresh n p (i+1)) : 2∣v := by
  obtain ⟨⟨eq,fee⟩,no⟩ := (fresh_last n p i).mp yes
  rw [show i+1+15=i+15+1 by omega,Function.iterate_succ_apply' _ (i+15),
      Function.iterate_succ_apply' _ i,before,
      show collatzStep (2*v)=v by simp [collatzStep]] at eq
  rw [collatzStep] at eq
  split at eq
  · next par =>
    rw [Nat.even_iff] at par
    have same : (collatzStep^[i+15]) p=2*v := by omega
    rw [show i+1+15=i+15+1 by omega,oddMoves.eq_2 p (i+15),oddMoves.eq_2 n i,
      before,same] at fee
    exact False.elim (no ⟨same.trans before.symm,by omega⟩)
  next par =>
    rw [Nat.even_iff] at par
    omega

theorem last_bit (long : 3≤r) (pos : 0<s) (seg : segmentAt r s t) :
    fresh (home t) (visitor t) (whenAt r s) ↔ reads r s=true ∧ segmentAt r (s+1) t := by
  have eq := local_difference seg long
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have top := (fall_at seg).1
  have h := fall_at (show segmentAt r m t from
    ⟨seg.1,(pow_dvd_pow 2 (Nat.le_succ m)).trans seg.2⟩)
  let v := (collatzStep^[whenAt r m.succ]) (home t)
  have prior : (collatzStep^[whenAt r m]) (home t)=2*v := by
    have line := h.1.symm.trans top
    rw [pow_succ,Nat.mul_assoc] at line
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) line
  have one : segmentAt r (m.succ+1) t ↔ 2∣v := by
    rw [segmentAt,and_iff_right seg.1,top,pow_succ]
    exact ⟨Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _),Nat.mul_dvd_mul_left _⟩
  have even (good : 2∣v) :
      fresh (home t) (visitor t) (whenAt r m.succ) ↔ reads r m.succ=true := by
    rw [reads,eq,exact]
    exact cross prior h.2 (Nat.mod_eq_zero_of_dvd good) (entry t).1 (entry t).2
      (by unfold whenAt;omega : whenAt r m+15=37+(r+m.succ+(r-3))) (by omega)
  constructor
  · intro yes
    have tag := prior_even prior (p:=visitor t) yes
    exact ⟨(even tag).mp yes,one.mpr tag⟩
  rintro ⟨hit,bit⟩
  exact (even (one.mp bit)).mpr hit

theorem one_more_bit (pick : selected r k t) (long : 3≤r) (pos : 0<s)
    (room : s<width r) (tag : locate r=some (r+s)) (prefixBits : v ≡ t [MOD 2^(r+s)]) :
    fresh (home v) (visitor v) (whenAt r s) ↔ v ≡ t [MOD 2^(r+s+1)] := by
  have pre := (cylinder (restrict pick room.le)).mpr prefixBits
  have read := (reading pick long pos room).mpr ((reports pick long pos room).mp tag)
  rw [last_bit long pos pre,and_iff_right read,cylinder (restrict pick room),Nat.add_assoc]

theorem broad (pick : selected r k t) (long : 3≤r) (pos : 0<s) (room : s<width r)
    (tag : locate r=some (r+s)) (eq : v ≡ t [MOD 2^(r+s+1)]) :
    LocalFloor.Return (home v) := by
  have pre := eq.of_dvd (pow_dvd_pow 2 (Nat.le_succ _))
  have hit := (one_more_bit pick long pos room tag pre).mpr eq
  exact ⟨visitor v,(smaller v).1,(smaller v).2,_,_,hit.1.1.symm⟩

end CollatzMarks.ClockGap
