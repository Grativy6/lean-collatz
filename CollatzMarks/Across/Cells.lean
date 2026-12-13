import CollatzMarks.Across.Sound
import CollatzMarks.Across.Slots

/-! At checkpoint n=5+12q, the low six digits of q are
recoverable from n modulo 2187. Number the 729 refinements
by the next six digits of q. -/
namespace CollatzMarks.Across
open Finset
variable {a b c n : ℕ}

def column (x : ℕ) := 547*((x+2187-5)/3)%729

theorem low_column (q : ℕ) : column ((5+12*q)%2187)=q%729 := by
  let r := (5+12*q)%2187
  let z := (r+2187-5)/3
  have line : z+729*((5+12*q)/2187)=4*q+729 := by
    unfold z r; omega
  have same : z ≡ 4*q [MOD 729] := by
    calc
      z ≡ z+729*((5+12*q)/2187) [MOD 729] := Nat.ModEq.symm (Nat.add_mul_mod_self_left ..)
      _ ≡ 4*q+729 [MOD 729] := by rw [line]
      _ ≡ 4*q [MOD 729] := Nat.add_mod_right ..
  have unit : 547*4 ≡ 1 [MOD 729] := by decide
  have eq := same.mul_left 547
  rw [←Nat.mul_assoc] at eq
  exact eq.trans ((unit.mul_right q).trans (by rw [one_mul]))

def height (x : ℕ) := Tree.slot packed (Tree.index 6 (column x))
def wins (x u : ℕ) := root.read (column x+729*u)

theorem total (x : ℕ) :
    height x = ∑ u ∈ range 729, (wins x u).toNat := by
  unfold height
  rw [←computed, Tree.extract,Tree.count_sum]
  refine sum_congr rfl ?_
  intro u _
  exact congrArg Bool.toNat (Tree.decoded root
    (show column x < 3^6 from Nat.mod_lt _ (by decide : 0<729)) u)

theorem residue (c u : ℕ) (lo : c < 729) :
    column ((5+12*(c+729*u))%2187)=c := by
  rw [low_column,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo]

def suffix (n : ℕ) := (n/12/729)%729

theorem represents (mark : n%12=5) :
    wins (n%2187) (suffix n)=true ↔ Direct n 12 := by
  have eq : n=5+12*(n/12) := by omega
  have base : column (n%2187)=(n/12)%729 := by conv_lhs => rw [eq,low_column]
  rw [wins,base,answer]
  apply visible (by omega) mark le_rfl
  have split : (n/12)%729+729*suffix n=(n/12)%(729*729) := Nat.mod_mul.symm
  rw [split]
  have e : (n/12)%(729*729) ≡ n/12 [MOD 729*729] := Nat.mod_mod ..
  have a := (e.mul_left' 12).add_left 5
  rw [←eq] at a
  exact a.of_dvd (by decide)

end CollatzMarks.Across
