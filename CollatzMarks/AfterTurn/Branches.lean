import CollatzMarks.AfterTurn.Height

/-! A second rise of d ordinary odd updates. The next step after
the rise can merge with the explicit smaller start 27v+6. -/
namespace CollatzMarks.AfterTurn
open ExitBudget IntervalMap

def peak (v d : ℕ) := endValue (exitValue v) d
def base (v d : ℕ) := endValue (offer v) d
def leftTime (d : ℕ) := 9+2*d+1
def rightTime (d : ℕ) := 2*d+2

variable {v d : ℕ}

theorem smaller (v : ℕ) : 0<offer v ∧ offer v<start v := by
  unfold offer start;omega

theorem ratio (v : ℕ) : exitValue v+1=3*(offer v+1) := by
  unfold offer exitValue;ring

theorem rise_at (high : 2^d∣exitValue v+1) : 2^d∣offer v+1 := by
  rw [ratio] at high
  exact ((by decide : Nat.Coprime 2 3).pow_left d).dvd_of_dvd_mul_left high

theorem compare (high : 2^d∣exitValue v+1) :
    peak v d=3*base v d+2 := by
  have same : 2^d*(peak v d+1)=2^d*(3*(base v d+1)) := by
    rw [Nat.mul_left_comm (2^d) 3]
    unfold peak base endValue
    rw [Mirror.row high,Mirror.row (rise_at high),ratio,Nat.mul_left_comm (3^d)]
  have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos d) same
  omega

theorem high_base (high : 2^d∣exitValue v+1) (long : 3≤d) :
    2*start v≤base v d := by
  have m : 8*3^d≥27*2^d := by
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le long
    rw [pow_add,pow_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have b : 8*(2*start v+1)≤27*(offer v+1) := by unfold start offer;omega
  have eq : 2^d*(base v d+1)=3^d*(offer v+1) := Mirror.row (rise_at high)
  have le : 2^d*(8*(2*start v+1))≤2^d*(8*(base v d+1)) := by
    calc
      _ ≤ 2^d*(27*(offer v+1)) := Nat.mul_le_mul_left _ b
      _ = 27*2^d*(offer v+1) := by ring
      _ ≤ 8*3^d*(offer v+1) := Nat.mul_le_mul_right _ m
      _ = _ := by rw [Nat.mul_assoc,←eq];ring
  have := Nat.le_of_mul_le_mul_left le (Nat.two_pow_pos d)
  omega

theorem before (v d : ℕ) : (collatzStep^[9+2*d]) (start v)=peak v d := by
  rw [Nat.add_comm,Function.iterate_add_apply,entry];rfl

theorem after_step (v d : ℕ) :
    (collatzStep^[leftTime d]) (start v)=collatzStep (peak v d) := by
  rw [leftTime,Function.iterate_succ_apply',before]

/-- No ternary hypothesis is needed to use a positive result. -/
theorem hit (high : 2^d∣exitValue v+1) (side : peak v d%4=0) :
    (collatzStep^[leftTime d]) (start v)=(collatzStep^[rightTime d]) (offer v) := by
  have relation := compare high
  rw [after_step,rightTime,Function.iterate_succ_apply',Function.iterate_succ_apply']
  change collatzStep (peak v d)=collatzStep (collatzStep (base v d))
  simp only [collatzStep,Nat.even_iff]
  split_ifs <;> omega

theorem excludes (high : 2^d∣exitValue v+1) (side : peak v d%4=0) :
    ¬Minimum (start v) :=
  fun bad => (smaller v).2.not_ge (bad.floor (smaller v).1 ⟨_,_,hit high side⟩)

end CollatzMarks.AfterTurn
