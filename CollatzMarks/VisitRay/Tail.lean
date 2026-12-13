import CollatzMarks.VisitRay.Scale
import CollatzMarks.VisitRay.Interval

/-! A uniform cutoff for *all* visitors, independent of their
arrival time. A single comparison of strides suffices past the cutoff. -/
namespace CollatzMarks.VisitRay
variable {n d i k p j : ℕ}

/-- A valid route eventually starts below the target if it grows
more slowly, or if the strides tie and its base start is smaller. -/
def Wins (n d i p j : ℕ) :=
  velocity n d i p j < stride n d i ∨
    (velocity n d i p j = stride n d i ∧ p<n)

def Settled (n d i k : ℕ) := 2^halves n i ≤ 12*k ∧ 3^d+1 ≤ 12*k

private theorem gap {a b t : ℕ} (ha : t ∣ a) (hb : t ∣ b) (lt : a < b) :
    a+t ≤ b := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub hb ha)
  omega

private theorem both (n d i p j : ℕ) :
    12 ∣ stride n d i ∧ 12 ∣ velocity n d i p j := by
  unfold stride velocity
  exact ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _,dvd_mul_of_dvd_right (dvd_mul_right _ _) _⟩

private theorem fast_gap (fast : stride n d i < velocity n d i p j)
    (late : Settled n d i k) :
    stride n d i*k + 2^halves p j ≤ velocity n d i p j*k := by
  by_cases lb : halves p j ≤ halves n i
  · have h := Nat.mul_le_mul_right k (gap (both n d i p j).1 (both n d i p j).2 fast)
    rw [Nat.add_mul] at h
    have := (Nat.pow_le_pow_right (by decide : 0<2) lb).trans late.1
    omega
  let m := stride n d i
  let v := velocity n d i p j
  let a := 12*2^halves n i
  have ma : m = a*3^d := by unfold m a stride;ring
  have av : a ∣ v := by
    unfold a v velocity
    rw [←Nat.mul_assoc, Nat.mul_comm (2^_)]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 12 (pow_dvd_pow _ (by omega))) _
  obtain ⟨g,vg⟩ := Nat.exists_eq_add_of_le (show m ≤ v from fast.le)
  have cost : a ≤ g := by
    have := gap (show a ∣ m by rw [ma];exact dvd_mul_right ..) av fast
    change m+a ≤ v at this
    omega
  have h : 12*2^halves p j ≤ v := by
    unfold v velocity
    rw [←Nat.mul_assoc, Nat.mul_comm (2^_)]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have pay : 2^halves p j ≤ g*k := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<12)
    calc
      _ ≤ v := h
      _ = a*3^d+g := by rw [vg,ma]
      _ ≤ g*3^d+g := Nat.add_le_add_right (Nat.mul_le_mul_right _ cost) _
      _ = g*(3^d+1) := by ring
      _ ≤ g*(12*k) := Nat.mul_le_mul_left _ late.2
      _ = _ := by ring
  change m*k+_ ≤ v*k
  rw [vg,Nat.add_mul]
  exact Nat.add_le_add_left pay _

theorem comparison (ok : Ready n d i p j) (late : Settled n d i k) :
    guest n d i p j k < target n d i k ↔ Wins n d i p j := by
  unfold guest target Wins
  obtain ⟨a,b⟩ := common ok
  rcases lt_trichotomy (velocity n d i p j) (stride n d i) with slow|tie|fast
  · have low := Nat.lt_of_mul_lt_mul_left
      (a.trans_le (Nat.mul_le_mul_right _ slow.le))
    have pay := Nat.mul_le_mul_right k (gap (both n d i p j).2 (both n d i p j).1 slow)
    rw [Nat.add_mul] at pay
    have := late.1
    exact ⟨fun _ => .inl slow, fun _ => by omega⟩
  · simp [tie]
  have high := Nat.lt_of_mul_lt_mul_left
    ((Nat.mul_le_mul_right n fast.le).trans_lt b)
  have := fast_gap fast late
  constructor <;> intro h <;> omega

def Tail (n d i : ℕ) := ∃ p j, Ready n d i p j ∧ Wins n d i p j

theorem stable (pos : 0<n) (late : Settled n d i k) :
    By (target n d i k) d i ↔ Tail n d i := by
  rw [exact_test pos]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun ok => comparison ok late

end CollatzMarks.VisitRay
