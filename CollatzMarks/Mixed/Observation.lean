import CollatzMarks.Mixed.Nested

/-! Translate a forced child address back into an actual shortcut
reading. A conditional bit at the source need not be the same bit
at the observation point. -/
namespace CollatzMarks.Mixed.Split
open Sheet
open private profile_end profile_shift from CollatzMarks.Window
variable {k b d inv r : ℕ} {rs : List ℕ} {ws : List Block} {row : Row}

def bit (b k : ℕ) := decide (k/2^b%2=1)
def oddOutput (b k : ℕ) := decide ((shortcut^[b]) k%2=1)

theorem next_address (k b : ℕ) :
    k%2^(b+1)=if bit b k then 2^b+k%2^b else k%2^b := by
  let v := k%2^(b+1)
  have lo : v%2^b=k%2^b :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ b))
  have hi : v/2^b=k/2^b%2 := by unfold v;rw [pow_succ,Nat.mod_mul_right_div_self]
  have q := Nat.mod_add_div v (2^b)
  rw [lo,hi] at q
  change v=_
  simp only [bit,decide_eq_true_eq]
  split
  · rename_i yes;rw [yes,Nat.mul_one] at q;omega
  · rename_i no;rw [show k/2^b%2=0 by omega,Nat.mul_zero] at q;omega

theorem observation (known : k%2^b=r) :
    oddOutput b k = (bit b k != decide ((shortcutProfile b r).2%2=1)) := by
  have rep : 2^b*(k/2^b)+r=k := by rw [←known,Nat.div_add_mod]
  have profile := profile_shift b (k/2^b) r
  rw [rep] at profile
  have odd := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow (n:=(shortcutProfile b r).1))
  simp only [oddOutput,bit,←profile_end,profile]
  rw [Nat.add_mod,Nat.mul_mod,odd,one_mul,Nat.mod_mod]
  have par (u v : ℕ) : decide ((u%2+v%2)%2=1)=(decide (u%2=1) != decide (v%2=1)) := by
    by_cases a : u%2=1 <;> by_cases c : v%2=1 <;> simp [a,c] <;> omega
  exact par _ _

theorem forced_observation (bad : IntervalMap.Minimum k)
    (ok : aligned (b+1) d inv (both b rs) ws=true)
    (mem : row ∈ table rs ws) (h : priority b row=true)
    (known : k%2^b=row.r)
    (affected : keep row.low (k%3^d)≠keep row.high (k%3^d)) :
    oddOutput b k=(!exception row.r) := by
  have force := forced_bit bad ok mem h known affected
  rw [next_address,known] at force
  have value : bit b k=(!dropHigh b row.r) := by
    cases x : bit b k <;> cases y : dropHigh b row.r <;>
      simp [x,y] at force ⊢
  rw [observation known,value,dropHigh]
  rw [show ((shortcutProfile b row.r).2%2 == 1)=decide ((shortcutProfile b row.r).2%2=1) by apply Bool.eq_iff_iff.mpr; simp]
  cases decide ((shortcutProfile b row.r).2%2=1) <;> cases exception row.r <;> rfl

end CollatzMarks.Mixed.Split
