import CollatzMarks.APath.Skip

/-! Compute the length and endpoint of the forced initial run.
An exact savings decision can then be made on the remaining tree. -/
namespace CollatzMarks.APath
open Origin Wide Cluster Receiver

def length (n : ℕ) := ((peel (key n)).1-1)/3

def endSource (n k : ℕ) := (128^k*key n / 27^k + 11)/101

def endExit (n k : ℕ) := (9*endSource n k-39)/64

theorem length_iff {n k : ℕ} (hn : 0<n) (pos : 0<k) :
    k≤length n ↔ 3^(3*k+1)∣key n := by
  obtain ⟨eq,rem⟩ := peel_spec (show 0<key n by unfold key;omega)
  unfold length
  constructor
  · intro le
    exact dvd_trans (pow_dvd_pow 3 (by omega : 3*k+1≤(peel (key n)).1))
      (by conv => rhs;rw [eq]
          exact dvd_mul_right _ _)
  · intro div
    by_contra! bad
    let a := (peel (key n)).1
    have hi : a+1≤3*k+1 := by unfold a;omega
    have strictly : 3^(a+1)∣key n := (pow_dvd_pow _ hi).trans div
    rw [pow_succ] at strictly
    have dvd : 3^a*3 ∣ 3^a*(peel (key n)).2 := by
      conv => rhs;rw [←eq]
      exact strictly
    exact rem (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (by positivity) dvd))

theorem skip {q r n k : ℕ} (src : Source q n r) (bits : n%8=7)
    (pos : 0<k) (cap : k≤length n) :
    Source (endExit n k) (endSource n k) 2 ∧
    ∀ d, read q 0 (k+d)=min n (read (endExit n k) k d) := by
  obtain ⟨w,m,t,mid,run,low,le,eq,rest⟩ :=
    block src bits ((length_iff (by omega) pos).mp cap)
  rw [if_neg pos.ne'] at run
  subst t
  have same : endSource n k=m := by
    rw [endSource,←eq,Nat.mul_div_cancel_left _ (by positivity)]
    unfold key
    omega
  have wh : endExit n k=w := by
    obtain ⟨_,u,e,f⟩ := mid
    rw [endExit,same]
    norm_num at e f
    omega
  rw [same,wh]
  refine ⟨mid,fun d => ?_⟩
  have price : n ≤ priceAt 0 q := by rw [priceAt,if_pos (by decide),recovered src]
  have lhs : read q 0 (k+d)≤n := (Receiver.stable src (Path.stop q)
    (k:=0) rfl (Nat.zero_le _)).1
  have rule := rest 0 n le_rfl price d
  rwa [min_eq_right lhs,Nat.zero_add k] at rule

theorem through {n q r d : ℕ} (src : Source q n r) (bits : n%8=7)
    (within : d≤length n) : read q 0 d=n := by
  apply same_price src
  by_cases pos : 0<d
  · have div := (length_iff (by omega) pos).mp within
    obtain ⟨_,m,_,_,_,low,_,eq,_⟩ := block src bits div
    have align : Aligned d 1 m n := by unfold Aligned;rw [eq]
    have prod : 27^d*3 ∣ 27^d*key m := by
      rw [eq,shift,←pow_succ]
      exact dvd_mul_of_dvd_right div _
    have res : 3 ∣ key m := Nat.dvd_of_mul_dvd_mul_left (by positivity) prod
    have lane : m%3=1 := by unfold key at res;omega
    exact (segment src bits align lane le_rfl).1
  · exact fun i h l => False.elim (by omega)

/-- The reader needs no recursion inside a forced run. -/
def quick (n q d : ℕ) :=
  if n%8≠7 ∨ length n=0 then read q 0 d
  else if d≤length n then n
  else min n (read (endExit n (length n)) (length n) (d-length n))

theorem exact {n q r : ℕ} (src : Source q n r) (d : ℕ) :
    quick n q d=read q 0 d := by
  unfold quick
  split
  · rfl
  · rename_i possible
    have bits : n%8=7 := by omega
    split
    · exact (through src bits (by assumption)).symm
    · have rule := (skip (k:=length n) src bits (by omega) le_rfl).2 (d-length n)
      rw [Nat.add_sub_of_le (by omega : length n ≤ d)] at rule
      exact rule.symm

end CollatzMarks.APath
