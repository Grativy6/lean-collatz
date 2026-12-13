import CollatzMarks.Full158.Exact

/-! Up to twelve odd updates, a direct path between checkpoints
from a strictly smaller start always has expanding multiplicative
part. There is no lower cutoff on either checkpoint. -/
namespace CollatzMarks.Across
open Reverse Thin
open private profile_end count_le from CollatzMarks.Window
variable {h s j n p : ℕ}

def check (h s : ℕ) :=
  decide (s < h ∨ 2^s < 3^h ∨ 3^h*(452+2^(s-h)) < 2^s*465)

theorem numerical :
    ∀ h ∈ List.range 13, ∀ s ∈ List.range 24, check h s=true := by decide +kernel

def low (u s : ℕ) : Bool :=
  let p := 5+12*u
  let x := shortcutProfile s p
  decide (x.1 > 12 ∨ x.2%12 ≠ 5 ∨ x.2 ≤ p ∨ 2^s < 3^x.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem small_table :
    ∀ u ∈ List.range 39, ∀ s ∈ List.range 24, low u s=true := by decide +kernel

theorem expansion (mark : p%12=5) (dest : n%12=5) (lt : p<n)
    (hit : (shortcut^[s]) p=n) (cap : odds s p ≤ 12) (len : s < 24) :
    2^s < 3^odds s p := by
  by_cases small : n < 464
  · have row := small_table (p/12) (List.mem_range.mpr (by omega)) s (List.mem_range.mpr len)
    have eq : shortcutProfile s p=(odds s p,n) := Prod.ext rfl
      ((by rw [←hit]; exact profile_end ..) : (shortcutProfile s p).2=n)
    rw [low,show 5+12*(p/12)=p by omega,eq] at row
    exact (of_decide_eq_true row).resolve_left (by omega) |>.resolve_left (by omega)
      |>.resolve_left (by omega)
  have bound : odds s p ≤ s := count_le ..
  have test := numerical (odds s p) (List.mem_range.mpr (by omega)) s (List.mem_range.mpr len)
  by_contra! no
  have strict := ((of_decide_eq_true test).resolve_left (by omega)).resolve_left (by omega)
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show 464 ≤ n by omega)
  have upper := (Side.scaled (Nat.add_sub_of_le bound)).2
  rw [hit] at upper
  have worse : 3^odds s p*(p+2^(s-odds s p)) < 2^s*(n+1) := calc
    _ ≤ 3^odds s p*(452+2^(s-odds s p)+k) := Nat.mul_le_mul_left _ (by omega)
    _ < 2^s*(465+k) := by rw [Nat.mul_add,Nat.mul_add (2^s)]; exact Nat.add_lt_add_of_lt_of_le strict (Nat.mul_le_mul_right _ no)
    _ = _ := by rw [show 465+k=n+1 by omega]
  exact worse.not_ge upper

theorem short (mark : p%12=5) (dest : n%12=5) (lt : p<n)
    (hit : (collatzStep^[j]) p=n) (cap : oddMoves p j ≤ 12) :
    ∃ s, s+oddMoves p j=j ∧ (shortcut^[s]) p=n ∧
      odds s p=oddMoves p j ∧ 2^s < 3^oddMoves p j := by
  obtain ⟨s,len,go⟩ := AfterTurn.finish (by omega : n%3≠1) hit
  change s+odds s p=j at len
  have bill := (Incoming.profile_bill s p).1
  rw [len] at bill
  have endpt := clock_lt (i:=0) lt hit.symm
  refine ⟨s,by omega,go,bill.symm,?_⟩
  rw [bill]
  exact expansion mark dest lt go (by omega) (by omega)

end CollatzMarks.Across
