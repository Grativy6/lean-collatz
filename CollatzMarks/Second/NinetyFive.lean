import CollatzMarks.Second.Silent
import CollatzMarks.Cluster.Early
import CollatzMarks.FirstMeeting
import Mathlib.Data.Nat.Log

/-! A family with a priced visitor at step 95 and an actual
drop at 96. The value 92 on the path from 27 will bound earlier
visitors on every lift of this finite parity word. -/
namespace CollatzMarks.Second.Line
open Reverse Thin Entrance
open private stays stays_ok from CollatzMarks.Cluster.Early
open private profile_end envelope from CollatzMarks.Window
variable {v t s a d q : ℕ}

def start (d q : ℕ) := 2^59*(3^d*q)+27
def height (d q : ℕ) := 3^(d+37)*(4*q)+92
def visitor (d q : ℕ) := 2*3^(d+36)*q+15

private def earlier : List ℕ :=
  List.range 27 ++ [28,29,32,34,35,38,40,44,46,52,53,58,64,70,76,80,88,106,160]

private theorem minimum (hit : (shortcut^[t]) v=92) : v=27 ∨ 29≤v := by
  by_contra! small
  have safe : v∈earlier :=
    (show ∀ n∈List.range 29, n≠27 → n∈earlier by decide +kernel) v
      (List.mem_range.mpr small.2) small.1
  have keep (i : ℕ) : (shortcut^[i]) v∈earlier := by
    induction i with
    | zero => exact safe
    | succ i prev =>
      rw [Function.iterate_succ_apply']
      exact (show ∀ x∈earlier, shortcut x∈earlier by decide +kernel) _ prev
  exact (show 92∉earlier by decide +kernel) (hit ▸ keep t)

private theorem once (pos : 0<t) : (shortcut^[t]) 92≠92 := by
  intro hit
  have never (j : ℕ) (live : 0<j) : (collatzStep^[j]) 92≠92 := by
    by_cases lo : j<17
    · exact (show ∀ i∈List.range 17, 0 < i → (collatzStep^[i]) 92≠92 by decide +kernel)
        j (List.mem_range.mpr lo) live
    rw [show j=j-17+17 by omega,Function.iterate_add_apply,
      show (collatzStep^[17]) 92=1 by decide +kernel]
    exact loop_avoids (by decide) _
  exact never (t+odds t 92) (by omega) ((Incoming.profile_bill t 92).2.trans hit)

theorem unique (first : (shortcut^[s]) v=92) (second : (shortcut^[t]) v=92) : s=t := by
  have bad {i j : ℕ} (lt : i < j) (a : (shortcut^[i]) v=92) (b : (shortcut^[j]) v=92) :
      False := by
    apply once (Nat.sub_pos_of_lt lt)
    rw [←a,←Function.iterate_add_apply,Nat.sub_add_cancel lt.le,b,a]
  exact le_antisymm (le_of_not_gt fun h => bad h second first)
    (le_of_not_gt fun h => bad h first second)

theorem charge (hit : (shortcut^[t]) v=92) (fee : odds t v=a) :
    27≤v ∧ 3^a*2^57≤2^t*3^37 := by
  rcases minimum hit with h|h
  · subst v
    have eq := unique hit (show (shortcut^[57]) 27=92 by decide +kernel)
    subst t
    rw [←fee]
    decide +kernel
  have top := (envelope t v).1
  rw [hit,show (shortcutProfile t v).1=a from fee] at top
  refine ⟨by omega,Nat.le_of_mul_le_mul_right ?_ (show 0<(30:ℕ) by decide)⟩
  calc
    _ = 3^a*30*2^57 := by ring
    _ ≤ 2^t*93*2^57 := Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_left _ (by omega : 30≤v+1)).trans top)
    _ ≤ _ := by rw [Nat.mul_assoc,Nat.mul_assoc];exact Nat.mul_le_mul_left _ (by decide)

theorem at_94 (d q : ℕ) :
    (collatzStep^[94]) (start d q)=height d q ∧ oddMoves (start d q) 94=37 := by
  have h := path (s:=57) (x:=27) (a:=37) (y:=92) (by decide +kernel) (4*(3^d*q))
  rw [show 2^57*(4*(3^d*q))+27=start d q by unfold start;ring,
    show 3^37*(4*(3^d*q))+92=height d q by unfold height;rw [pow_add];ring] at h
  exact h

theorem small_visitor (d q : ℕ) :
    0<visitor d q ∧ visitor d q<start d q ∧
    (collatzStep^[95]) (start d q)=collatzStep (visitor d q) ∧
    oddMoves (visitor d q) 1=1 := by
  rw [show 95=94+1 by rfl,Function.iterate_succ_apply',(at_94 ..).1]
  unfold height visitor start
  rw [pow_add 3 d,pow_add 3 d]
  simp only [oddMoves,oddUpdate,Function.iterate_zero_apply,collatzStep,Nat.even_iff]
  ring_nf
  split_ifs <;> omega

theorem exact_drop (d q : ℕ) :
    (∀ i ≤ 95, start d q≤(collatzStep^[i]) (start d q)) ∧
      (collatzStep^[96]) (start d q)=3^(d+37)*q+23 ∧
      (collatzStep^[96]) (start d q)<start d q := by
  have path := stays_ok (c:=2^59) (d:=27) (a:=2^59) (b:=27) (t:=95) (by decide +kernel) (3^d*q)
  refine ⟨path,?_⟩
  rw [show 96=95+1 by rfl,Function.iterate_succ_apply',(small_visitor ..).2.2.1]
  unfold visitor start
  rw [pow_add 3 d,pow_add 3 d]
  simp only [collatzStep,Nat.even_iff]
  ring_nf
  split_ifs <;> omega

end CollatzMarks.Second.Line
