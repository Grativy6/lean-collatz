import CollatzMarks.LocalFloor.Trit

/-! Pay a residue-dependent surcharge against the existing
prefix score. The only numerical comparisons use integer powers. -/
namespace CollatzMarks.LocalFloor
open Thin
open private reachable from CollatzMarks.Thin
variable {r d t a n : ℕ}

def extra (r : ℕ) : ℕ := match r with
  | 1 | 19 => 306
  | 2 | 11 => 612
  | 4 | 13 | 22 => 918
  | 5 => 485
  | 7 | 16 | 25 => 433
  | 8 => 179
  | 10 | 17 => 791
  | 20 => 1097
  | 26 => 358
  | _ => 0

def bar (d r : ℕ) := (306*d+2805+extra r)/485
def digit (t n : ℕ) := (shortcut^[t]) n%27

theorem stronger (d r : ℕ) : SievePath.bar d≤bar d r := by
  unfold bar SievePath.bar;omega

private theorem compare (r : ℕ) (h : r<27) :
    factor r^485*3^extra r < 27^485*3^1046 := by
  exact (by decide +kernel : ∀ v∈List.range 27,
    factor v^485*3^extra v < 27^485*3^1046) _ (List.mem_range.mpr h)

set_option exponentiation.threshold 2048 in
private theorem ratio (hr : r<27) (low : 485*a+1046≤306*t+extra r) :
    factor r*1048577^t*3^a < 27*2097152^t := by
  by_contra! weak
  have h := Nat.pow_le_pow_left weak 485
  have base : 1048577^485*3^306≤2097152^485 := by decide +kernel
  have est := Nat.pow_le_pow_left base t
  rw [mul_pow,pow_right_comm 1048577,pow_right_comm 2097152] at est
  have upper : factor r^485*3^(a*485)<27^485*3^(306*t) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=3^extra r)
    calc
      _ = (factor r^485*3^extra r)*3^(a*485) := by ring
      _ < (27^485*3^1046)*3^(a*485) :=
        Nat.mul_lt_mul_of_pos_right (compare _ hr) (by positivity)
      _ ≤ _ := by
        rw [Nat.mul_assoc,Nat.mul_assoc (27^485),←pow_add,←pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have cost := Nat.mul_lt_mul_of_pos_left upper (by positivity : 0<(1048577^t)^485)
  rw [mul_pow,mul_pow,mul_pow,←pow_mul 3 a] at h
  rw [←pow_mul 3 306] at est
  have finish := Nat.mul_le_mul_left (27^485) est
  rw [Nat.mul_left_comm] at finish
  apply cost.not_ge
  exact finish.trans (h.trans_eq (by ring))

theorem enough (unit : n%3≠0) (bad : ¬Resolved n) (d : ℕ) :
    bar d (digit (11+d) n) ≤ odds (11+d) n := by
  let t := 11+d
  obtain ⟨j,go⟩ := reachable n t
  have low := price bad ⟨j,0,go⟩ (SievePath.prime unit t)
  have high := SievePath.growth unit bad t
  have gate : 27*2097152^t≤factor (digit t n)*1048577^t*3^(odds t n) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<n+1)
    calc
      _ = 2097152^t*(27*(n+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ low
      _ = factor (digit t n)*(2097152^t*((shortcut^[t]) n+1)) := by unfold digit;ring
      _ ≤ _ := Nat.mul_le_mul_left _ high
      _ = _ := by ring
  by_contra! short
  have hr : digit t n<27 := Nat.mod_lt _ (by decide)
  exact gate.not_gt (ratio hr (by unfold bar at short;unfold t;omega))

end CollatzMarks.LocalFloor
