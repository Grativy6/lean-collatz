import CollatzMarks.ClockGap.Early

/-! At these four deadlines the six-odd visitor cannot be
replaced by any checkpoint spending five or fewer extra odds. -/
namespace CollatzMarks.ClockGap
open Side Table Entrance
variable {r a i s d t : ℕ}

theorem start_line (seed : selected r 0 a) (small : a<2^(3*r+4))
    (pick : selected r 0 t) : ∃ i, home t=(line r a).value i := by
  have eq := (select_iff seed).mp pick
  rw [width,show r+(2*r+2+2)=3*r+4 by omega,pow_zero,Nat.mul_one] at eq
  have rem : t%2^(3*r+4)=a := by unfold Nat.ModEq at eq;rwa [Nat.mod_eq_of_lt small] at eq
  refine ⟨t/2^(3*r+4),?_⟩
  have rep := Nat.mod_add_div t (2^(3*r+4))
  rw [rem] at rep
  rw [Route.Line.value,line];dsimp only
  conv_lhs => rw [←rep]
  unfold home;ring

def fiveTest (r s a : ℕ) :=
  selected r 0 a ∧ a<2^(3*r+4) ∧
  2^(12+r+s)∣(line r a).stride ∧
  (shortcutProfile (12+r+s) (home a)).1=8+r ∧
  priceTree (line r a) 160 (r+13)
    (Row.image (line r a) (12+r+s) (8+r))=true

instance : Decidable (fiveTest r s a) := by unfold fiveTest;infer_instance

theorem five_test (test : fiveTest r s a) (pick : selected r 0 t) :
    ¬By t 5 (whenAt r s) := by
  obtain ⟨seed,small,dv,cost,guard⟩ := test
  obtain ⟨u,source⟩ := start_line seed small pick
  obtain ⟨go,paid⟩ := Row.line dv cost u
  rintro ⟨p,lt,mark,h⟩
  rw [source] at lt h
  rw [at_last,show whenAt r s=12+r+s+(8+r) by unfold whenAt;omega,go,paid,
    show 8+r+5=r+13 by omega] at h
  exact priceTree_ok guard lt mark h

theorem earlier_price (le : d ≤ i) {h : ℕ} (yes : By t d h) : By t i h := by
  obtain ⟨p,lt,mark,m,hm,j,go,pay⟩ := yes
  exact ⟨p,lt,mark,m,hm,j,go,by omega⟩

end CollatzMarks.ClockGap
