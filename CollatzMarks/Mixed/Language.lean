import CollatzMarks.Mixed.Phase

/-! Track parity and the terminal residue while reversing. The word
is written in the order in which a search reads it after a switch. -/
namespace CollatzMarks.Phase
open IntervalMap ExitBudget

inductive Step where
  | E
  | O
deriving DecidableEq, Repr
open Step

/-- A path of inverse shortcuts. E doubles. O must be an actual
odd predecessor, equivalently 3y + 1 = 2x. -/
inductive Back : ℕ → List Step → ℕ → Prop
  | nil (x : ℕ) : Back x [] x
  | even {x y : ℕ} {w : List Step} : Back (2*x) w y → Back x (E::w) y
  | odd {x y z : ℕ} {w : List Step} : 3*z+1=2*x → Back z w y → Back x (O::w) y

abbrev State := Bool × Bool

def act (s : State) : Step → State
  | E => (false,s.1)
  | O => (true,s.2)

def run (s : State) (w : List Step) := w.foldl act s

def encodes (s : State) (x : ℕ) :=
  (s.1=true ↔ x%2=1) ∧ (s.2=true ↔ Single x)

def ready (s : State) := s.1 && s.2

def after (w : List Step) := ready (run (true,false) w)

variable {s : State} {x y k : ℕ} {w : List Step}

theorem encodes.ready_iff (h : encodes s x) : ready s=true ↔ Live x := by
  rw [ready,Bool.and_eq_true,h.1,h.2,Live]

theorem Back.track (path : Back x w y) (initial : encodes s x) : encodes (run s w) y := by
  induction path generalizing s with
  | nil => exact initial
  | @even x y w tail ih =>
    apply ih (s:=act s E)
    exact ⟨by simp [act], initial.1.trans single_even.symm⟩
  | @odd x y z w link tail ih =>
    apply ih (s:=act s O)
    exact ⟨by simp [act];omega, initial.2.trans (single_inverse link).symm⟩

theorem Back.meet (path : Back x w y) : Meet x y := by
  induction path with
  | nil x => exact ⟨0,0,rfl⟩
  | @even x y w _ ih => exact Meet.trans ⟨0,1,by simp [collatzStep]⟩ ih
  | @odd x y z w link _ ih =>
    have odd : z%2≠0 := by omega
    have next : shortcut z=x := by rw [shortcut,if_neg odd,link];omega
    exact Meet.trans ⟨0,_,((ordinary_shortcut z).trans next).symm⟩ ih

theorem after_iff (first : Live x) (path : Back (3*x+2) w y) :
    after w=true ↔ Live y := by
  apply encodes.ready_iff
  apply path.track
  exact ⟨by have := first.1;simp;omega, by simp [switch_flips,first.2]⟩

/-- No second switch is required when the word ends cold. No test
at x is needed either. The first live condition follows unless the
first half already gives a smaller partner. -/
theorem collapse (start : Meet k x) (size : 2≤x) (near : x<2*k)
    (path : Back (3*x+2) w y) (active : 2≤y) (inside : y<2*k) (cold : after w=false) :
    ∃ p>0, p<k ∧ (p=x/2 ∨ p=y/2) ∧ Meet k p := by
  by_cases live : Live x
  · have impossible : ¬Live y := by rw [←after_iff live path,cold];decide
    have go := (half impossible).symm.trans path.meet.symm
    exact Mixed.switch start go size near (by omega) (by omega)
  exact ⟨x/2,by omega,by omega,.inl rfl,start.trans (half live)⟩

end CollatzMarks.Phase
