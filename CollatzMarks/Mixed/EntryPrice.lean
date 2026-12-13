import CollatzMarks.Mixed.TwoPrefixes
import CollatzMarks.Mirror.Roots

/-! One extra arrival at the second odd step can change the
identity of the smaller partner before it changes existence. -/
namespace CollatzMarks.Entrance
open Reverse Mirror ExitBudget
open private scale prefix_price from CollatzMarks.Mirror.Required
open private tight_quotient from CollatzMarks.Mirror.Prefix

theorem depth_three {d : ℕ} (cap : d≤11) : ¬Possible false 3 d := by
  have no := (noMirror_complete (r:=3) (h:=7) (n:=30) (by decide +kernel)).mp
    (by decide +kernel)
  rw [first_clock (r:=3) (h:=8) (a:=39) (by decide) (by decide +kernel)
    (by decide +kernel) (fun a t hit ct => no a t hit ct)]
  interval_cases d <;> decide

private theorem seed {a t u x n : ℕ} (base : n+1=4*u)
    (high : 3≤a) (odd : a%2=1) (go : (minusStep^[t]) a=4) (ct : count a t=2)
    (bal : x+a=2^(t-2)*(4*u)) (low : 1024*(x+1)≤59049*n) :
    x+15=128*u := by
  have no := (noMirror_complete (r:=2) (h:=4) (n:=12) (by decide +kernel)).mp
    (by decide +kernel) a t go ct
  have less : t<8 := by
    by_contra! late
    have cover : Covered 2 0 := (first_trit (by decide)).mono (by decide)
    have cmp := scale cover ct go (by norm_num;exact base : n+1=2^2*3^0*u) bal
    have bound := Nat.mul_le_mul_right n (Nat.mul_le_mul_right 4
      (Nat.pow_le_pow_right (by decide : 0<2) (show 6≤t-(2+0) by omega)))
    norm_num at cmp bound
    omega
  have eq : t=7 := by omega
  subst t
  have hit : Seed 2 5 a := ⟨high,odd,go,ct⟩
  have h := (all_roots (n:=22) (by decide +kernel) _).mp hit
  rw [show roots 2 5 22=[15] by decide +kernel] at h
  simp only [List.mem_singleton] at h
  norm_num at bal
  omega

private theorem tail {i n u p x : ℕ} (size : 7≤n) (base : n+1=4*u)
    (small : p<n) (go : (collatzStep^[i]) p=x) (odd : x%2=1)
    (eq : x+15=128*u) (lo : 9≤oddMoves p i) (hi : oddMoves p i≤10) :
    n%729=45 ∧ n≤2*p+1 := by
  have tight : i≤2*oddMoves p i := by
    by_contra! over
    have cmp := spare go odd rfl over
    have cases : oddMoves p i=9 ∨ oddMoves p i=10 := by omega
    rcases cases with e|e <;> rw [e] at cmp <;> norm_num at cmp <;> omega
  obtain ⟨_,v,a,b⟩ := tight_quotient go odd rfl tight
  have cases : oddMoves p i=9 ∨ oddMoves p i=10 := by omega
  rcases cases with e|e <;> rw [e] at a b <;> norm_num at a b <;> omega

theorem new_entry {n p j : ℕ} (size : 7≤n) (run : 4∣n+1)
    (small : p<n) (hit : (collatzStep^[j]) p=4*(collatzStep^[4]) n)
    (bill : oddMoves p j≤12) : n%729=45 ∧ n≤2*p+1 := by
  have enough : 11≤oddMoves p j := by
    by_contra! cheap
    have h := charges (s:=8) (r:=2) (by decide) run small hit (by omega)
    exact (by decide : ¬9≤8) ((depth_two _).mp h)
  obtain ⟨u,base⟩ := run
  obtain ⟨i,t,parts,odd,ct⟩ := odd_suffix (by decide : 0<2) (by omega : 2≤oddMoves p j)
  rw [parts,Nat.add_comm,Function.iterate_add_apply] at hit
  rw [parts,oddMoves_add,ct] at bill enough
  have feeLow : 9≤oddMoves p i := by omega
  have feeHigh : oddMoves p i≤10 := by omega
  have rise : (collatzStep^[4]) n+1=3^2*u := end_eq (r:=2) base
  obtain ⟨a,high,go,price,bal⟩ := (opposite rise).mp ⟨hit,ct⟩
  have par : a%2=1 := by
    have := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 2∣4) u) (2^(t-2))
    omega
  have cmp := prefix_price (marked:=false) (s:=10) small (by omega) (by simp) odd
    (by omega) (by omega)
  have value := seed base high par go price bal cmp
  exact tail (i:=i) size base small rfl odd value feeLow feeHigh

end CollatzMarks.Entrance
