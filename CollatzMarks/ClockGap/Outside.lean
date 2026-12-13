import CollatzMarks.ClockGap.Delay

/-! The clock search is guaranteed to fail through a growing
part of the fall. Later in that fall one odd move is enough.
The visitor chosen here need not be the first one. -/
namespace CollatzMarks.ClockGap
open Thin Entrance Reverse
variable {r k t s : ℕ}

def lower (r k : ℕ) := max 4 (2*((r-(2*k+8))/6))
def upper (r : ℕ) := 6*((r-1)/10)+5

theorem excluded (pick : Side.selected r k t) (long : 3≤r) :
    ¬Side.By t (6+k) (20+2*r+lower r k) := by
  rintro ⟨p,lt,mark,seen⟩
  by_cases small : lower r k≤4
  · exact Side.missed long pick lt mark (seen.extend (by omega))
  have eq : lower r k=2*((r-(2*k+8))/6) := by unfold lower at *;omega
  rw [eq] at seen
  exact delay pick (by unfold lower at small;omega)
    (even_two_mul _) lt mark seen

theorem upper_room (long : 3≤r) : upper r + 2≤Side.width r := by
  unfold upper Side.width;omega

theorem upper_ratio (r : ℕ) : 13*3^r≤24*2^r*2^upper r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases small : r≤10
    · interval_cases r <;> decide
    have h := ih (r-10) (by omega)
    have e : upper r=upper (r-10)+6 := by unfold upper;omega
    have eq (n : ℕ) : n^r=n^(r-10)*n^10 := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
    rw [e,eq 3,eq 2,pow_add]
    calc
      _ = (13*3^(r-10))*3^10 := by ring
      _ ≤ _ := Nat.mul_le_mul h (by decide : (3:ℕ)^10≤2^10*2^6)
      _ = _ := by ring

def level (r t : ℕ) := (collatzStep^[20+2*r+upper r]) (Side.home t)
def partner (r t : ℕ) := (level r t-1)/3

theorem direct (pick : Side.selected r k t) (long : 3≤r) :
    partner r t < Side.home t ∧ partner r t%12=5 ∧
    collatzStep (partner r t)=level r t := by
  have room := upper_room long
  have line : Side.high r t=2^upper r*level r t := (falling pick (by omega)).1
  have four : 4∣level r t := by
    have div : 2^(upper r+2)∣Side.high r t :=
      (pow_dvd_pow 2 room).trans ⟨_,(Side.shape pick).1⟩
    rw [line,pow_add] at div
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) div
  have rem : level r t%9=7 := by
    have tag : Side.high r t%9=8 := by
      obtain ⟨a,b⟩ := Side.top long pick;omega
    have modpow : 2^upper r ≡ 5 [MOD 9] := by
      let m := (r-1)/10
      have f := (by decide : (2:ℕ)^6 ≡ 1 [MOD 9]).pow m
      rw [←pow_mul,one_pow] at f
      rw [upper,pow_add];exact (f.mul_right 32).trans (by decide)
    have h := modpow.mul_right (level r t)
    rw [←line] at h
    unfold Nat.ModEq at h;omega
  have positive : 0<level r t := by omega
  have lt : level r t < 3*Side.home t := by
    have high := Side.height (Side.run pick)
    have cost : 8*(Side.turn t+1)≤13*Side.home t := by unfold Side.turn Side.home;omega
    apply Nat.lt_of_mul_lt_mul_left (a:=8*2^r*2^upper r)
    calc
      _ = 8*2^r*Side.high r t := by rw [line];ring
      _ < 8*2^r*(Side.high r t+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = 3^r*(8*(Side.turn t+1)) := by rw [Nat.mul_assoc,high];ring
      _ ≤ _ := Nat.mul_le_mul_left _ cost
      _ = 13*3^r*Side.home t := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (upper_ratio r)
      _ = _ := by ring
  rw [collatzStep,if_neg (by rw [Nat.even_iff];unfold partner;omega)]
  unfold partner;omega

theorem included (pick : Side.selected r k t) (long : 3≤r) :
    Side.By t 0 (20+2*r+upper r) := by
  obtain ⟨lt,rem,hit⟩ := direct pick long
  refine ⟨_,lt,rem,_,le_rfl,1,hit,?_⟩
  have le := upper_room long
  rw [(falling pick (show upper r≤Side.width r by omega)).2]
  simp [oddMoves,oddUpdate,show partner r t%2≠0 by omega];omega

end CollatzMarks.ClockGap
