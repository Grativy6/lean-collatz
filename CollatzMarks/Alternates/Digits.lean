import CollatzMarks.Alternates.Lookup

/-! Three more trits of the same input index separate a plain
meeting from the best possible marked meeting. -/
namespace CollatzMarks.Alternates
open ClockCheck Reverse

def nextThree (q : ℕ) := q/3^41%27

theorem refine_cost (q : ℕ) :
    fits true q ↔ fits false q ∧ nextThree q=digit (row q) := by
  change q%3^44=code (row q)+3^41*digit (row q) ↔
    q%3^41=code (row q) ∧ q/3^41%27=digit (row q)
  rw [show (3:ℕ)^44=3^41*27 by decide +kernel,Nat.mod_mul]
  have small := (raw (row q)).1
  constructor
  · intro eq
    have lo := congrArg (· % 3^41) eq
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_mod,Nat.mod_eq_of_lt small] at lo
    rw [lo] at eq
    exact ⟨lo,Nat.eq_of_mul_eq_mul_left (by decide : 0<3^41) (Nat.add_left_cancel eq)⟩
  rintro ⟨lo,hi⟩
  rw [lo,hi]

theorem address (i : Row) (z : ℕ) :
    let q := code i+3^41*z
    row q=i ∧ fits false q ∧ (fits true q ↔ z%27=digit i) := by
  intro q
  have low : q%3^41=code i := by
    unfold q
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (raw i).1]
  have same : q%3=code i%3 :=
    (show q ≡ code i [MOD 3^41] from low.trans (Nat.mod_eq_of_lt (raw i).1).symm).of_dvd
      (by decide : 3∣3^41)
  have chosen : row q=i := by
    have e := (raw i).2.2.1
    unfold row at e ⊢;rw [same];exact e
  have yes : fits false q := by
    change q%3^41=code (row q);rw [chosen,low]
  refine ⟨chosen,yes,?_⟩
  rw [refine_cost,and_iff_right yes,chosen,nextThree]
  unfold q
  rw [Nat.add_mul_div_left _ _ (by decide : 0<3^41),Nat.div_eq_of_lt (raw i).1,zero_add]

private theorem section_eq (i : Row) (z : ℕ) :
    8*(sourceLine false i).eval (digit i+27*z)=9*(sourceLine true i).eval z+7 := by
  have low : 8*(ordinaryBase i+2^103*digit i)=9*markedBase i+7 := by cases i <;> decide +kernel
  change 8*(2^103*(digit i+27*z)+ordinaryBase i)=9*(3*2^106*z+markedBase i)+7
  calc
    _ = 8*(ordinaryBase i+2^103*digit i)+8*2^103*27*z := by ring
    _ = _ := by rw [low];ring

theorem relation {q : ℕ} (h : fits true q) :
    8*quoteFor false q=9*quoteFor true q+7 := by
  have div : q/3^41=digit (row q)+27*(q/3^44) := by
    have e := Nat.mod_add_div (q/3^41) 27
    rw [show q/3^41%27=digit (row q) from (refine_cost q).mp h |>.2,
      Nat.div_div_eq_div_mul,show (3:ℕ)^41*27=3^44 by decide +kernel] at e
    exact e.symm
  change 8*(sourceLine false (row q)).eval (q/3^41)=9*(sourceLine true (row q)).eval (q/3^44)+7
  rw [div,section_eq]

theorem shortcut {q : ℕ} (h : fits true q) :
    let p := quoteFor true q
    let u := quoteFor false q
    p<u ∧ u%27=20 ∧ (collatzStep^[5]) p=u ∧ oddMoves p 5=2 := by
  have eq := relation h
  have mark : quoteFor true q%12=5 := checkpoint ..
  have odd : quoteFor false q%2=1 := by
    change (2^103*(q/3^41)+ordinaryBase (row q))%2=1
    have low : ordinaryBase (row q)%2=1 := by generalize row q=i;cases i <;> decide +kernel
    rw [Nat.add_mod,Nat.mul_mod (2^103),show 2^103%2=0 by decide +kernel,zero_mul,
      Nat.zero_mod,zero_add,Nat.mod_mod,low]
  have path : History 3 (quoteFor true q) [2,1] (quoteFor false q) :=
    history_of_affine (by omega) (by simp) odd (by norm_num [numerator,offset];omega)
  exact ⟨by omega,by omega,path.ordinary,history_cost path⟩

end CollatzMarks.Alternates
