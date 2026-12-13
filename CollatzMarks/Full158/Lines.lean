import CollatzMarks.Full158.Rise

/-! Every short rise fixes low bits of t. The corresponding affine
lines keep the higher digits free. -/
namespace CollatzMarks.Full158
open Route Entrance
variable {s j r t y a : ℕ}

def low (r : ℕ) := First158.index % 2^r

theorem low_part (div : 2^r ∣ Side.turn t+1) (le : r ≤ 158) :
    t = 2^r*(t/2^r)+low r := by
  have ref : 2^r ∣ Side.turn First158.index+1 :=
    (pow_dvd_pow 2 le).trans First158.reference.1
  have eq := (Nat.modEq_zero_iff_dvd.mpr div).trans (Nat.modEq_zero_iff_dvd.mpr ref).symm
  have h := (eq.add_right_cancel' 1).add_left_cancel' 1366328
  have unit := (by decide : Nat.Coprime 2 14348907).pow_left r
  have rem : t%2^r=low r := h.cancel_left_of_coprime unit
  rw [←rem,Nat.div_add_mod]

def startLine (r : ℕ) : Line := ⟨8957952*2^r, Side.home (low r)⟩
def heightLine (s j a : ℕ) : Line :=
  ⟨3^j*(14348907*2^a),3^j*((Side.turn (low (j+s+a))+1)/2^(j+s))-1⟩

theorem lines (row : Level t s j y) (div : 2^(j+s+a) ∣ Side.turn t+1)
    (le : j+s+a ≤ 158) :
    ∃ q, Side.home t=(startLine (j+s+a)).value q ∧ y=(heightLine s j a).value q := by
  let q := t/2^(j+s+a)
  have eq : t=2^(j+s+a)*q+low (j+s+a) := low_part div le
  refine ⟨q,?_,?_⟩
  · conv_lhs => rw [eq]
    unfold Side.home startLine Line.value; dsimp; unfold Side.home; ring
  let z := Side.turn (low (j+s+a))+1
  have split : Side.turn t+1=2^(j+s)*(14348907*2^a*q)+z := by
    conv_lhs => rw [eq]
    unfold z Side.turn; rw [pow_add 2 (j+s)]; ring
  have tail := divides row
  rw [split,Nat.dvd_add_right (dvd_mul_right ..)] at tail
  have pos : 0 < z/2^(j+s) := Nat.div_pos
    (Nat.le_of_dvd (by unfold z; omega) tail) (Nat.two_pow_pos _)
  have base : 0 < 3^j*(z/2^(j+s)) := by positivity
  have answer : y+1 = 3^j*(14348907*2^a*q+z/2^(j+s)) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (j+s))
    unfold Level at row
    rw [row,Nat.mul_left_comm (2^(j+s)),Nat.mul_add (2^(j+s)),Nat.mul_div_cancel' tail,←split]
  rw [Nat.mul_add,←Nat.mul_assoc] at answer
  change y=3^j*(14348907*2^a)*q+(3^j*(z/2^(j+s))-1)
  rw [Nat.mul_assoc] at answer
  rw [Nat.mul_assoc _ _ q]
  omega

def test (s j : ℕ) := Side.priceTree (startLine (j+s)) 48 (j+20)
  (FirstCheckpoint.twice (FirstCheckpoint.twice (heightLine s j 0)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
set_option Elab.async false in
theorem small_table (b : Fin 29) :
    test 0 (b.val+1)=true ∧ test 1 (b.val+1)=true := by
  fin_cases b <;> as_aux_lemma => decide +kernel

theorem side_base : Side.priceTree (startLine 3) 48 20 (heightLine 1 0 2)=true :=
  by decide +kernel

end CollatzMarks.Full158
