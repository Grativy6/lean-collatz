import CollatzMarks.UnitMinimum

/-! Finite bounds for a least exception among positive integers prime to
three. Only the stronger, interval-specific rule uses a 71-bit premise. -/
namespace CollatzMarks.Guards

open Thin CollatzMarks.Cycle
open private reachable from CollatzMarks.Thin
open private count_le from CollatzMarks.Window
open private local_growth from CollatzMarks.CycleGate

theorem transport (j t : ℕ) : ReachesOne ((shortcut^[t]) j) ↔ ReachesOne j := by
  obtain ⟨i,h⟩ := reachable j t
  rw [←h,reachesOne_iterate_iff]

/-- A possibly nonunit start can be reduced to a smaller unit by removing
leading powers of two and then taking one odd shortcut. -/
theorem small_finishes {n z : ℕ} (fail : LeastUnitFailure n)
    (pos : 0<z) (small : 3*z+1<2*n) : ReachesOne z := by
  obtain ⟨a,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  have le : u ≤ z := eq.symm ▸ Nat.le_mul_of_pos_left u (Nat.two_pow_pos a)
  have ho := Nat.odd_iff.mp odd
  have su : shortcut u=(3*u+1)/2 := by simp [shortcut,ho]
  have finishes : ReachesOne (shortcut u) := fail.smaller _ (by omega) (by omega)
  rw [←reachesOne_iterate_iff z a,eq,halve_pow]
  exact (transport u 1).mp finishes

private theorem growth {n t : ℕ} (fail : LeastUnitFailure n) :
    2^t*4478976^(odds t n)*(shortcut^[t]) n ≤
      (3*4478976+1)^(odds t n)*n :=
  local_growth fun i ↦ (fail.above checked_floor).trans_le (fail.high i)

/-- The rational bound comes from the local verified floor. It holds
at every positive time, even long after the binary digits run out. -/
def enough (t u : ℕ) : Prop := 6956*t < 11025*u

instance (t u : ℕ) : Decidable (enough t u) := by unfold enough;infer_instance

theorem line {n t : ℕ} (fail : LeastUnitFailure n) (pos : 0<t) :
    enough t (odds t n) := by
  let u := odds t n
  have bound : 2^t*4478976^u ≤ (3*4478976+1)^u :=
    Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left _ (fail.high t)).trans (growth fail)) fail.positive
  have positive : 0<u := by
    by_contra! zero
    rw [show u=0 by omega,pow_zero,pow_zero,mul_one] at bound
    exact (Nat.pow_lt_pow_right (by decide : 1<2) pos).not_ge bound
  exact ratio_upper (by decide : 0<4478976) positive bound (by decide +kernel)

/-- On the original gate this comparison retains exactly the old
threshold. The next possible fraction between the bounds requires
numerator at least 12079. -/
theorem same_line {t u : ℕ} (pos : 0<t) (lim : t<12079) :
    enough t u ↔ aboveLine t u := by
  unfold enough aboveLine
  constructor
  · intro hi
    by_contra! low
    have lo : 1054*u < 665*t := by omega
    have := (between (by decide) lo hi).1
    omega
  · omega

/-- Reserve one percent for every started block of 32768 odd inputs.
Include the endpoint shift in the last block. -/
def blocks (k : ℕ) := k/32768+1

def below (t k a : ℕ) := decide (6*101^(blocks k)*3^k ≤ 100^(blocks k)*a*2^t)

set_option exponentiation.threshold 32768 in
private theorem one_block :
    100*(4478976+1)^32768 ≤ 101*4478976^32768 := by decide +kernel

private theorem margin (k : ℕ) :
    100^(blocks k)*(4478976+1)^(k+1) ≤ 101^(blocks k)*4478976^(k+1) := by
  have bulk := Nat.pow_le_pow_left one_block (blocks k)
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul] at bulk
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le
    (show k+1 ≤ 32768 * blocks k by unfold blocks;omega)
  rw [hd,pow_add _ (k+1) d,pow_add 4478976 (k+1) d,←Nat.mul_assoc,←Nat.mul_assoc] at bulk
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0<4478976) (n:=d))
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 4478976≤4478976+1) d)).trans bulk

/-- A true flag bounds the current value by a multiple of n/6.
This estimate is valid for any length of the prefix. -/
theorem below_sound {n t a : ℕ} (fail : LeastUnitFailure n)
    (test : below t (odds t n) a=true) : 6*((shortcut^[t]) n+1) ≤ a*n := by
  let u := odds t n
  let y := (shortcut^[t]) n
  let F := 4478976
  let b := blocks u
  have ok : 6*101^b*3^u ≤ 100^b*a*2^t := of_decide_eq_true test
  have high : F≤y := (fail.above checked_floor).le.trans (fail.high t)
  have shift : F*(y+1) ≤ (F+1)*y := by rw [Nat.mul_succ,Nat.succ_mul];omega
  have upper : 2^t*F^(u+1)*(y+1) ≤ 3^u*(F+1)^(u+1)*n := by
    calc
      _ = 2^t*F^u*(F*(y+1)) := by ring
      _ ≤ 2^t*F^u*((F+1)*y) := Nat.mul_le_mul_left _ shift
      _ = (F+1)*(2^t*F^u*y) := by ring
      _ ≤ (F+1)*((3*F+1)^u*n) := Nat.mul_le_mul_left _ (growth fail)
      _ ≤ (F+1)*((3*(F+1))^u*n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by rw [mul_pow];ring
  have positive : 0<100^b*2^t*F^(u+1) := Nat.mul_pos
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)) (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_left _ positive
  calc
    _ = 6*100^b*(2^t*F^(u+1)*(y+1)) := by unfold y;ring
    _ ≤ 6*100^b*(3^u*(F+1)^(u+1)*n) := Nat.mul_le_mul_left _ upper
    _ = (6*3^u*n)*(100^b*(F+1)^(u+1)) := by ring
    _ ≤ (6*3^u*n)*(101^b*F^(u+1)) := Nat.mul_le_mul_left _ (margin u)
    _ = (6*101^b*3^u)*(F^(u+1)*n) := by ring
    _ ≤ (100^b*a*2^t)*(F^(u+1)*n) := Nat.mul_le_mul_right _ ok
    _ = _ := by ring

/-- Use a=8 with the intrinsic bound alone. The additional information
about the short-cycle interval permits a=9. -/
def Policy (n a : ℕ) := a=8 ∨ (a=9 ∧ Floor (2^71) ∧ n≤sweep)

theorem side_finishes {n a z : ℕ} (fail : LeastUnitFailure n) (scope : Policy n a)
    (pos : 0<z) (small : 12*z+6 ≤ a*n) : ReachesOne z := by
  rcases scope with rfl|⟨rfl,floor,top⟩
  · exact small_finishes fail pos (by omega)
  · unfold sweep at top
    exact floor _ pos (by omega)

end CollatzMarks.Guards
