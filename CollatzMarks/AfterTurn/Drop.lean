import CollatzMarks.AfterTurn.Cells
import CollatzMarks.Cluster.Cases

/-! A concrete difference between touching a smaller orbit and
descending below the supplied starting number. -/
namespace CollatzMarks.AfterTurn
open Cluster

theorem Clear.no_drop {n H J : ℕ} (ok : Clear n H J) : ∀ i≤H, n≤(collatzStep^[i]) n := by
  intro i li
  by_contra! small
  exact ok _ small i li 0 (Nat.zero_le _) rfl

/-- If the peak permits L halvings and the last one crosses the
threshold, the earlier values in the halving run were all high. -/
theorem dip {n i z L : ℕ} (safe : ∀ j ≤ i, n≤(collatzStep^[j]) n)
    (go : (collatzStep^[i]) n=2^L*z) (drop : z<n) (before : n≤2*z) :
    FirstDrop n (i+L) := by
  refine ⟨by rw [Nat.add_comm,Function.iterate_add_apply,go,halve_pow];exact drop,?_⟩
  intro j lt
  rcases le_total j i with early|late
  · exact safe _ early
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le late
  have low : d<L := by omega
  have split : 2^L*z=2^d*(2^(L-d)*z) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le low.le]
  rw [Nat.add_comm,Function.iterate_add_apply,go,split,halve_pow]
  exact before.trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.two_pow_pos _)
    (dvd_pow_self 2 (by omega : L-d≠0))))

def highLabel (v : ℕ) := v%2^21=1644923
def lowLabel (v : ℕ) := v%2^21=854395
def middleLabel (v : ℕ) := v%2^21=932219

theorem high_shape {v : ℕ} (label : highLabel v) :
    2^12∣exitValue v+1 ∧ peak v 12%512=0 ∧ start v≤2*(peak v 12/512) ∧
    peak v 12/512<start v := by
  norm_num [highLabel] at label
  have run : 2^12∣exitValue v+1 := by norm_num [exitValue];omega
  have eq : 2^12*(peak v 12+1)=3^12*(exitValue v+1) := Mirror.row run
  refine ⟨run,?_⟩
  norm_num [start,exitValue] at eq ⊢
  omega

theorem paid_early {v : ℕ} (label : highLabel v) (digits : 3^21∣v) :
    Clear (start v) 33 42 ∧ Paid v 12 26 ∧ FirstDrop (start v) 42 := by
  obtain ⟨run,side,prior,small⟩ := high_shape label
  have clear : Clear (start v) 33 42 := seven.clear (entry v) (by decide : 0<12) run
    (pay_trits (J:=42) digits 4)
  have ok := hit run (by omega)
  refine ⟨clear,⟨_,(smaller v).2,_,le_rfl,_,le_rfl,ok⟩,?_⟩
  have go : (collatzStep^[33]) (start v)=2^9*(peak v 12/512) := by
    rw [show 33=9+2*12 by decide,before]
    exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero side)).symm
  exact dip (i:=33) (L:=9) (n:=start v) (z:=peak v 12/512) clear.no_drop go small prior

theorem low_late {v : ℕ} (label : lowLabel v) (digits : 3^21∣v) :
    Clear (start v) 51 42 := by
  have run : 2^21∣exitValue v+1 := by norm_num [lowLabel,exitValue] at *;omega
  exact seven.clear (entry v) (by decide : 0<21) run (pay_trits (J:=42) digits 4)

theorem no_middle {v : ℕ} (label : middleLabel v) (digits : 3^21∣v) :
    ¬Paid v 12 42 := by
  norm_num [middleLabel] at label
  have run : 2^12∣exitValue v+1 := by norm_num [exitValue];omega
  have eq : 2^12*(peak v 12+1)=3^12*(exitValue v+1) := Mirror.row run
  norm_num [exitValue] at eq
  rw [paid_iff (by decide) run digits]
  omega

end CollatzMarks.AfterTurn
