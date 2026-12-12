import CollatzMarks.HistoryPrice.Single

/-! Full preimage prices, without an imposed elapsed time. A
new layer is a disjoint union over its different intermediates. -/
namespace CollatzMarks.Cluster.Repeated
open Finset

def level (w : ℕ) : ℕ → Finset ℕ
  | 0 => {w}
  | k+1 => (level w k).biUnion fibre

def size (w k : ℕ) := (level w k).card

theorem member (w k n : ℕ) : n ∈ level w k ↔ arrival k n=w := by
  induction k generalizing n with
  | zero => simp [level,arrival]
  | succ k ih =>
    simp only [level,mem_biUnion,belongs,ih,arrival,Function.iterate_succ_apply]
    simp

theorem next_size (w k : ℕ) :
    size w (k+1)=size w k+2*∑ y ∈ level w k, rank y := by
  rw [size,level,card_biUnion]
  · simp only [Cluster.count,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,mul_one,size]
    omega
  intro x _ y _ ne
  rw [Function.onFun,disjoint_left]
  exact fun n hx hy ↦ ne (((belongs ..).mp hx).symm.trans ((belongs ..).mp hy))

theorem first (w : ℕ) : size w 1=2*rank w+1 := by
  rw [next_size];simp [size,level,Nat.add_comm]

theorem nondecreasing (w : ℕ) : Monotone (size w) :=
  monotone_nat_of_le_succ (fun k ↦ by rw [next_size];omega)

theorem flat {w : ℕ} (h : w%3≠2) : rank w=0 := by
  have no : (4*w+1)%3≠0 := by omega
  rw [rank,Origin.peel,dif_neg (by tauto)]

theorem forced {w n : ℕ} (h : w%3≠2) (eq : jump n=w) : n=4*w := by
  have c := bound (n:=n) ⟨eq,rfl⟩
  rw [flat h] at c
  exact (at_zero ..).mp ⟨eq,by omega⟩

theorem singleton {w : ℕ} (h : w%3≠2) (k : ℕ) : level w k={4^k*w} := by
  induction k with
  | zero => simp [level]
  | succ k ih =>
    ext n
    rw [level,ih,mem_biUnion,mem_singleton,pow_succ',Nat.mul_assoc]
    have step : (4^k*w)%3≠2 := by
      rw [Nat.mul_mod,four_mod k]
      omega
    constructor
    · rintro ⟨y,hy,go⟩
      rw [mem_singleton] at hy
      subst y
      exact forced step ((belongs ..).mp go)
    intro eq
    exact ⟨_,mem_singleton_self _,(belongs ..).mpr ((at_zero ..).mpr eq).1⟩

theorem long {w : ℕ} (hw : w%3=2) (k : ℕ) : size w k+2≤size w (k+1) := by
  have root : 4^k*w ∈ level w k := (member ..).mpr ((none ..).mpr rfl).1
  have live : (4^k*w)%3=2 := by
    rw [Nat.mul_mod,four_mod k,hw]
  have good : 0<rank (4^k*w) := by
    by_contra! bad
    obtain ⟨f,no⟩ := factors (4^k*w)
    rw [show rank (4^k*w)=0 by omega,pow_zero,one_mul] at f
    omega
  have more := single_le_sum (f:=rank) (fun y _ ↦ Nat.zero_le _) root
  rw [next_size];omega

end CollatzMarks.Cluster.Repeated
