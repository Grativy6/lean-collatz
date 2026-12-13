import CollatzMarks.VisitRay.Tail

/-! For fixed allowance and ordinary deadline, the visitor question
is eventually periodic, with explicit uniform period and cutoff.
Both bounds favor simple replay over sharpness. -/
namespace CollatzMarks.VisitRay
variable {n d i k : ℕ}

def period (d i : ℕ) := 2^i * (12*3^d)
def bound (d i : ℕ) := (max (2^i) (3^d+1)+11)/12

theorem after (pos : 0<n) (late : bound d i ≤ k) :
    By (n+period d i*k) d i ↔ Tail n d i := by
  have less : halves n i ≤ i := Nat.sub_le ..
  obtain ⟨q,hq⟩ := pow_dvd_pow 2 less
  have large : 0 < q := Nat.pos_of_ne_zero fun z => by
    rw [z,mul_zero] at hq
    exact (Nat.two_pow_pos i).ne' hq
  have grow := Nat.le_mul_of_pos_left k large
  have high := Nat.pow_le_pow_right (by decide : 0<2) less
  have ok : Settled n d i (q*k) := by unfold Settled; unfold bound at late; omega
  have same : n+period d i*k = target n d i (q*k) := by
    rw [period,hq,target,stride]; ring
  rw [same,stable pos ok]

theorem periodic (large : period d i * bound d i < n) :
    By (n+period d i) d i ↔ By n d i := by
  have hp : 0 < period d i := by unfold period; positivity
  let a := (n-1)%period d i+1
  let b := (n-1)/period d i
  have small : 0<a := Nat.succ_pos _
  have late : bound d i ≤ b :=
    (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; omega)
  have rep : n = a+period d i*b := by
    have := Nat.mod_add_div (n-1) (period d i)
    unfold a b;omega
  have shift : n + period d i = a+period d i*(b+1) := by
    rw [Nat.mul_succ,←Nat.add_assoc,←rep]
  have current : By n d i ↔ Tail a d i := by
    conv_lhs => rw [rep]
    exact after small late
  exact (shift ▸ after small (Nat.le_succ_of_le late) :
    By (n+period d i) d i ↔ Tail a d i).trans current.symm

end CollatzMarks.VisitRay
