import CollatzMarks.Mirror.Realize
import CollatzMarks.LongReturn.Family

/-! The price of requiring the smaller partner to be 5 modulo 12
is always one or two extra odd updates when the original can vary. -/
namespace CollatzMarks.Mirror
open Reverse
open private crude from CollatzMarks.Mirror.Required

/-- k is the full odd cost, including the r odd operations in the suffix. -/
def LeastPrice (marked : Bool) (r k : ℕ) : Prop :=
  r≤k ∧ Possible marked r (k-r) ∧ ∀ s, Possible marked r s → k≤r+s

theorem Possible.mono {marked : Bool} {r s u : ℕ}
    (h : Possible marked r s) (le : s≤u) : Possible marked r u := by
  obtain ⟨pos,w,p,j,small,ok,long,first,cheap⟩ := h
  exact ⟨pos,w,p,j,small,ok,long,first,by omega⟩

theorem least_of_adjacent {marked : Bool} {r s : ℕ}
    (yes : Possible marked r (s+1)) (no : ¬Possible marked r s) :
    LeastPrice marked r (r+(s+1)) := by
  refine ⟨by omega,by rwa [Nat.add_sub_cancel_left],?_⟩
  intro u h
  by_contra! e
  exact no (h.mono (by omega))

theorem least_exists (marked : Bool) {r : ℕ} (pos : 0<r) :
    ∃ k, LeastPrice marked r k := by
  classical
  obtain ⟨v,p,a,_,_,all⟩ := LongReturn.family r (r+2) 0 pos (by omega) (by omega)
  have entry := all 0
  simp only [Nat.mul_zero,Nat.add_zero] at entry
  obtain ⟨_,exactRun,hit⟩ := entry
  have cost := hit.price
  have valid : ∃ s, Possible marked r s := by
    refine ⟨18*r/5+54,pos,raised v,p,_,?_,fun _ => hit.mark,
      exactRun.divides (by omega),?_,cost.le.trans (Nat.le_add_left ..)⟩
    · exact hit.less.trans_le (by unfold start raised;omega)
    · apply transfer
      rw [show 18+(2*r-1)=17+2*r by omega]
      exact hit.fresh
  refine ⟨r+Nat.find valid,Nat.le_add_right ..,?_,fun s ok =>
    Nat.add_le_add_left (Nat.find_min' valid ok) r⟩
  rw [Nat.add_sub_cancel_left];exact Nat.find_spec valid

/-- The same subtract-one path is enough to pay for the checkpoint.
Two extra odd operations buy a factor 9/4 against a fee of two. -/
theorem two_more {r s : ℕ} (ok : Possible false r s) :
    Possible true r (s+2) := by
  obtain ⟨_,a,t,big,par,hit,cnt,rate⟩ := required ok
  refine (price_iff ..).mpr ⟨ok.1,by omega,a,t,big,par,hit,cnt,?_⟩
  rw [show fee false=1 by rfl,one_mul] at rate
  rw [show fee true=2 by rfl,pow_add,pow_add 3]
  calc
    _ = 8*(2^s*(2^(t-r)*4)) := by ring
    _ < 8*(3^s*2^r) := Nat.mul_lt_mul_of_pos_left rate (by decide)
    _ ≤ 9*(3^s*2^r) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

/-- Dropping the checkpoint condition always saves at least one odd move. -/
theorem one_less {r s : ℕ} (ok : Possible true r s) :
    Possible false r (s-1) := by
  obtain ⟨pos,a,t,big,par,hit,cnt,rate⟩ := required ok
  obtain _|s := s
  · omega
  rw [show fee true=2 by rfl,pow_succ,pow_succ 3] at rate
  have paid : 0<s := by
    by_contra! h
    have lo := crude a t
    rw [cnt,hit] at lo
    have := (Nat.mul_le_mul_left (2^r) big).trans lo
    rw [show s=0 by omega,pow_zero,pow_zero] at rate
    omega
  refine (price_iff ..).mpr ⟨ok.1,paid,a,t,big,par,hit,cnt,?_⟩
  change 1*2^s*(2^(t-r)*4)<3^s*2^r
  rw [one_mul]
  have scaled : 4*(2^s*(2^(t-r)*4)) < 3*(3^s*2^r) := by
    convert rate using 1 <;> ring
  omega

theorem premium {r k l : ℕ} (any : LeastPrice false r k) (marked : LeastPrice true r l) :
    l=k+1 ∨ l=k+2 := by
  have lower := any.2.2 _ (one_less marked.2.1)
  have upper := marked.2.2 _ (two_more any.2.1)
  have pos := (required marked.2.1).1
  have := any.1
  omega

/-- Both minima exist at every positive rise. The formulas concern two
separate optimizations. The minimizing originals need not agree. -/
theorem all_rises {r : ℕ} (pos : 0<r) :
    ∃ k l, LeastPrice false r k ∧ LeastPrice true r l ∧ (l=k+1 ∨ l=k+2) := by
  obtain ⟨k,any⟩ := least_exists false pos
  obtain ⟨l,marked⟩ := least_exists true pos
  exact ⟨k,l,any,marked,premium any marked⟩

end CollatzMarks.Mirror
