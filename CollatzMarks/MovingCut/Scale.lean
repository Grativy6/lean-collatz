import CollatzMarks.Across.Three

/-! Make the location of the last odd step explicit. Up to
twelve excess odd moves, endpoints within the stated scale bounds
admit the same strict multiplier test as the direct problem. -/
namespace CollatzMarks.MovingCut
open Thin
open private count_le profile_end from CollatzMarks.Window
open private weighted_ceiling from CollatzMarks.ReverseDepth
variable {a b h s p n i x : ℕ}

def gate (h : ℕ) := 2^Nat.clog 2 (3^h)

theorem thresholds :
    ∀ h ∈ List.range 13,
      3^h*(2^h*1044) + gate h*(2*3^h) < gate h*(2^h*1056) := by decide +kernel

theorem amp (lo : 1044 ≤ p) (cap : h ≤ 12) (bad : 3^h ≤ 2^s) :
    3^h*(2^h*p) + 2^s*(2*3^h) < 2^s*(2^h*(p+12)) := by
  have base := thresholds h (List.mem_range.mpr (by omega))
  have share : gate h ≤ 2^s :=
    Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow bad)
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le share
  have gap : 2*3^h < 2^h*1056 :=
    Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_left ..) base)
  have start : 3^h*(2^h*1044) + 2^s*(2*3^h) < 2^s*(2^h*1056) := by
    rw [eq,Nat.add_mul,Nat.add_mul,←Nat.add_assoc]
    exact Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_left _ gap.le)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [show 1044+u+12=1056+u by omega,Nat.mul_add, Nat.mul_add,
    Nat.add_right_comm,Nat.mul_add (2^h) 1056,Nat.mul_add (2^s)]
  exact Nat.add_lt_add_of_lt_of_le start (Nat.mul_le_mul_right _ bad)

def test (u i a : ℕ) :=
  let p := 5+12*u
  let v := shortcutProfile i p
  let h := a+v.1
  decide (12 < h ∨ 2^i*(3^a*(v.2+1)) < 2^max i (Nat.clog 2 (3^h))*(p+12))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
set_option Elab.async false in
theorem table (u : Fin 87) :
    ∀ i ∈ List.range 26, test u.val i 0=true ∧ test u.val i 1=true := by
  fin_cases u <;> as_aux_lemma => decide +kernel

theorem short (gap : p+12 ≤ n) (lo : 2^b*n ≤ 3^a*(x+1))
    (cost : a ≤ 1) (hit : (shortcut^[i]) p=x) (cap : a+odds i p ≤ 12) :
    i < 26 := by
  have small : p < 2^2*x := by
    have lead := (Nat.le_mul_of_pos_left n (Nat.two_pow_pos b)).trans lo
    have hi := lead.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) cost))
    omega
  obtain ⟨paid,go⟩ := Incoming.profile_bill i p
  have h := weighted_ceiling p (i+odds i p)
  rw [go,hit,paid] at h
  have win := h.trans_lt (Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos _))
  rw [←Nat.mul_assoc,←pow_add] at win
  have len : i+odds i p < 3*odds i p+2 := by
    by_contra! high
    exact (Nat.lt_of_mul_lt_mul_right win).not_ge (Nat.pow_le_pow_right (by decide) high)
  omega

end CollatzMarks.MovingCut
