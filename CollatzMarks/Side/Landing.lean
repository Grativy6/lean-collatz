import CollatzMarks.Side.Select

/-! A scheduled landing is an actual smaller checkpoint on
the ordinary orbit. No convergence hypothesis enters the calculation. -/
namespace CollatzMarks.Side
open Entrance Reverse
variable {r k t p : ℕ}

def high (r t : ℕ) := (collatzStep^[20+2*r]) (home t)
def low (r t : ℕ) := (collatzStep^[20+2*r+width r]) (home t)

theorem run (s : selected r k t) : 2^r∣turn t+1 := by
  have h := s.1.of_dvd (pow_dvd_pow 2 (by omega : r≤r+(width r+2)))
  have div := Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)))
  exact (((by decide : Nat.Coprime 2 3).pow_left r).pow_right r).dvd_of_dvd_mul_left div

theorem height (rise : 2^r∣turn t+1) :
    2^r*(high r t+1)=3^r*(turn t+1) := by
  unfold high
  rw [Nat.add_comm 20,Function.iterate_add_apply,(entry t).1]
  exact Mirror.row rise

theorem shape (s : selected r k t) :
    high r t=2^width r*low r t ∧ low r t%4=1 := by
  have eq := s.1
  rw [←height (run s),pow_add 2 r] at eq
  have h := Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos r).ne' eq
  rw [Nat.add_comm 1] at h
  have rem := h.add_right_cancel' 1
  rw [pow_add] at rem
  have dv : 2^width r∣high r t :=
    Nat.modEq_zero_iff_dvd.mp ((rem.of_dvd (dvd_mul_right ..)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  obtain ⟨v,hv⟩ := dv
  rw [hv] at rem
  have h4 : v ≡ 1 [MOD 4] := Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos _).ne'
    (show 2^width r*v ≡ 2^width r*1 [MOD 2^width r*4] from by rw [Nat.mul_one];exact rem)
  have land : low r t=v := by
    rw [low,Nat.add_comm,Function.iterate_add_apply]
    change (collatzStep^[width r]) (high r t)=v
    rw [hv,halve_pow]
  rw [land]
  exact ⟨hv,h4⟩

theorem landing (s : selected r k t) :
    low r t<home t ∧ low r t%12=5 := by
  obtain ⟨eq,mark⟩ := shape s
  have three : high r t%3=2 := by
    have a : 3∣3^r*(turn t+1) := dvd_mul_of_dvd_right (by unfold turn;omega) _
    rw [←height (run s)] at a
    have := ((by decide : Nat.Coprime 3 2).pow_right r).dvd_of_dvd_mul_left a
    omega
  have two : 2^width r ≡ 1 [MOD 3] := by
    rw [width,←Nat.mul_succ,pow_mul]
    simpa only [one_pow] using (by decide : (2:ℕ)^2 ≡ 1 [MOD 3]).pow (r+1)
  have same := two.mul_right (low r t)
  rw [←eq,one_mul] at same
  have rem : low r t%3=2 := same.symm.trans (show high r t ≡ 2 [MOD 3] from three)
  refine ⟨?_,by omega⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=2^width r)
  rw [←eq]
  calc
    _ < high r t+1 := by omega
    _ ≤ 2^r*(high r t+1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    _ = 3^r*(turn t+1) := height (run s)
    _ ≤ 4^r*(4*home t) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
      (by unfold turn home;omega)
    _ = _ := by rw [width,pow_add,pow_mul];ring

theorem delayed (s : selected r k t) :
    (∀ p<home t, p%12=5 → ¬Seen p (home t) (6+k) (20+2*r)) ∧
    low r t<home t ∧ low r t%12=5 :=
  ⟨fun _ lt mark => demanded (run s) (cost_free s) lt mark,landing s⟩

end CollatzMarks.Side
