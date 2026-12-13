import CollatzMarks.Second.Bands

/-! Separate a replayable positive example from the externally
evaluated finite search. The exclusion theorems below keep their
finite hypotheses visible. -/
namespace CollatzMarks.Second.Line
open Reverse Entrance
variable {d q H w t : ℕ}

def highLift := 576359392501035856
def highSeed := 36791535
def highStart := start 237 highLift
def highVisitor := 2^37*((raised 453 highLift highSeed+1)/3^37)-1

set_option maxRecDepth 8000 in
theorem actual237 :
    0<highVisitor ∧ highVisitor<highStart ∧
    (collatzStep^[801]) highVisitor=(collatzStep^[94]) highStart ∧
    oddMoves highVisitor 801=311 ∧ oddMoves highStart 94=37 := by
  let v := (raised 453 highLift highSeed+1)/3^37
  have pref := LongReturn.ones
    (show highVisitor+1=2^37*v by unfold v;decide +kernel)
    (show raised 453 highLift highSeed+1=3^37*v by unfold v;decide +kernel)
  have tail := return_path (d:=237) (t:=453) (w:=highSeed) (by decide +kernel)
    (by decide +kernel) highLift
  obtain ⟨go,cost⟩ := at_94 237 highLift
  refine ⟨by decide +kernel,by decide +kernel,?_,?_,cost⟩
  · rw [show 801=453+(237+37)+2*37 by rfl,Function.iterate_add_apply,pref.1,tail.1]
    exact go.symm
  rw [show 801=2*37+(453+(237+37)) by rfl,oddMoves_add,pref.1,pref.2,tail.2]

theorem paid237 : Visit highStart (237+37) 94 := by
  obtain ⟨pos,small,hit,bill,left⟩ := actual237
  exact ⟨_,pos,small,94,le_rfl,801,hit,by rw [bill,left]⟩

theorem cap37 (h : Admits d 37 w t) : w≤98287397 := by
  have low := h.2.2.2
  norm_num at low
  omega

/-- Each seed in this interval has zero or one visit to 92.
The antecedent can be checked by walking to 1 or to 92 and
comparing the two integer coefficients of q and the constant. -/
def ClearFrom (D : ℕ) :=
  ∀ w≤98287397, w%2=1 → ∀ t, (shortcut^[t]) w=92 →
    ∀ d≥D, Thin.odds t w=d+37 →
    3^37*(2^59*3^d)≤2^37*2^t*4 ∧ 3^37*27<2^37*(w+1)

theorem late_from {D : ℕ} (screen : ClearFrom D) (far : D≤d) :
    Visit (start d q) (d+37) H ↔ 95≤H := by
  refine threshold ?_ (now ..)
  intro early
  obtain ⟨v,l,ok,yes⟩ := test_iff.mp early
  obtain ⟨slope,off⟩ := screen v (cap37 ok) ok.1 l ok.2.1 d far ok.2.2.1
  have less := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q slope) off
  have h := price_limit ok yes
  ring_nf at less h
  exact less.not_ge h

/-- This condition keeps the actual prefix into the lifted seed.
The time on the incoming path remains unrestricted. -/
def NoneAtOne :=
  ∀ w≤98287397, w%2=1 → ∀ t, (shortcut^[t]) w=92 →
    ∀ d>0, Thin.odds t w=d+37 → ¬Sender (start d 1) (raised t 1 w) 37

theorem one_from (screen : NoneAtOne) (pos : 0<d) :
    Visit (start d 1) (Nat.log 3 (start d 1)) H ↔ 95≤H := by
  rw [log_value]
  refine threshold ?_ (now ..)
  intro early
  obtain ⟨v,l,ok,yes⟩ := test_iff.mp early
  exact screen v (cap37 ok) ok.1 l ok.2.1 d pos ok.2.2.1 yes

end CollatzMarks.Second.Line
