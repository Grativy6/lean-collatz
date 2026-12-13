import CollatzMarks.ClockGap.Read
import CollatzMarks.Side.Entries

/-! Fill the finite interval below the general delay bound. Each
test is on the entire selected progression and checks all earlier
ordinary positions. A failed inverse search supplies no assertion. -/
namespace CollatzMarks.ClockGap
open Side Route Entrance

def line (r a : ℕ) : Line := ⟨8957952*2^(3*r+4),home a⟩

def blocked (r s a : ℕ) :=
  selected r 0 a ∧ a<2^(3*r+4) ∧
  2^(12+r+s) ∣ (line r a).stride ∧
  (shortcutProfile (12+r+s) (home a)).1=8+r ∧
  priceTree (line r a) 160 (r+14)
    (Table.Row.image (line r a) (12+r+s) (8+r))=true

instance (r s a : ℕ) : Decidable (blocked r s a) := by unfold blocked;infer_instance

theorem line_test {r s a t : ℕ} (test : blocked r s a)
    (sel : selected r 0 t) : ¬By t 6 (whenAt r s) := by
  obtain ⟨init,small,div,cost,ok⟩ := test
  have eq := (select_iff init).mp sel
  rw [width,show r+(2*r+2+2)=3*r+4 by omega,pow_zero,Nat.mul_one] at eq
  have rem : t%2^(3*r+4)=a := by unfold Nat.ModEq at eq; rwa [Nat.mod_eq_of_lt small] at eq
  let i := t/2^(3*r+4)
  have source : home t=(line r a).value i := by
    have repr : a+2^(3*r+4)*i=t := by rw [←rem];exact Nat.mod_add_div ..
    rw [Line.value,line];dsimp only
    conv_lhs => rw [←repr]
    unfold home;ring
  obtain ⟨go,paid⟩ := Table.Row.line div cost i
  rintro ⟨p,lt,mark,hit⟩
  rw [source] at lt hit
  rw [at_last,show whenAt r s=12+r+s+(8+r) by unfold whenAt;omega,go,paid,
    show 8+r+6=r+14 by omega] at hit
  exact priceTree_ok ok lt mark hit

end CollatzMarks.ClockGap
