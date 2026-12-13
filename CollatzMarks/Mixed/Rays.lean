import CollatzMarks.Mixed.Relay
import Mathlib.Logic.Relation

/-! An edge here acts on a whole progression. The same letter must work
at every parameter. The even and odd inputs are parametrized by their
integer halves. On an odd input the output is exactly the switch
applied to that half. -/
namespace CollatzMarks.Uniform
open Mixed

def even (x : Ray) : Ray := ⟨2*x.a,2*x.b⟩
def odd (x : Ray) : Ray := ⟨2*x.a,2*x.b+1⟩
def sw (x : Ray) : Ray := ⟨3*x.a,3*x.b+2⟩
def late (x : Ray) : Ray := ⟨3*x.a,3*x.b+1⟩

def Guard (k x : Ray) := 2≤x.b ∧ x.b<2*k.b ∧ x.a≤2*k.a
def Small (k x : Ray) := 0<x.b ∧ x.b<k.b ∧ x.a≤k.a

inductive Edge : Ray → Ray → Prop
  | halve (x : Ray) : Edge (even x) x
  | turn (x : Ray) : Edge (odd x) (sw x)

inductive Rise : Ray → Ray → Prop
  | turn (x : Ray) : Rise (odd x) (sw x)

abbrev Up := Relation.ReflTransGen Edge
abbrev Run := Relation.ReflTransGen Rise

/-- A uniform meeting, before either progression needs to split. -/
def Link (x y : Ray) := ∃ z, Up x z ∧ Up y z
def Done (k x : Ray) := ∃ y, Small k y ∧ Link x y

variable {k x y z p : Ray}

theorem ext (a : x.a=y.a) (b : x.b=y.b) : x=y := by
  cases x;cases y;congr

theorem branch (h : x.a%2=0) : (∃ p, x=even p) ∨ (∃ p, x=odd p) := by
  by_cases r : x.b%2=0
  · exact .inl ⟨⟨x.a/2,x.b/2⟩,ext (by simp [even];omega) (by simp [even];omega)⟩
  · exact .inr ⟨⟨x.a/2,x.b/2⟩,ext (by simp [odd];omega) (by simp [odd];omega)⟩

theorem odd_split (h : x.a%2=0) (o : x.b%2=1) : ∃ p, x=odd p := by
  rcases branch h with ⟨p,rfl⟩|ok
  · simp [even] at o
  exact ok

theorem even_split (h : x.a%2=0) (o : x.b%2=0) : ∃ p, x=even p := by
  rcases branch h with ok|⟨p,rfl⟩
  · exact ok
  simp [odd] at o

theorem shift_split (h : x.a%3=0) (o : x.b%3=2) : ∃ p, x=sw p :=
  ⟨⟨x.a/3,x.b/3⟩,ext (by simp [sw];omega) (by simp [sw];omega)⟩

theorem Edge.forward (k : Ray) (h : Edge x y) : move k x 'U'=some y := by
  cases h with
  | halve p =>
    simp [move,even,shortcutGain,shortcut]
  | turn p =>
    simp [move,odd,sw,shortcutGain,shortcut];omega

theorem Edge.unique : Relator.RightUnique Edge := by
  intro a b c f g
  exact Option.some.inj ((f.forward a).symm.trans (g.forward a))

theorem Link.of_up (h : Up x y) : Link x y := ⟨y,h,.refl⟩
theorem Link.edge (h : Edge x y) : Link x y := .of_up (.single h)
theorem Link.id (x : Ray) : Link x x := .of_up .refl

theorem Link.symm (h : Link x y) : Link y x := by
  obtain ⟨z,a,b⟩ := h
  exact ⟨z,b,a⟩

theorem Link.trans (h : Link x y) (g : Link y z) : Link x z := by
  obtain ⟨u,a,b⟩ := h
  obtain ⟨v,c,d⟩ := g
  rcases Relation.ReflTransGen.total_of_right_unique Edge.unique b c with e | e
  · exact ⟨v,a.trans e,d⟩
  · exact ⟨u,a,d.trans e⟩

theorem Done.pull (h : Link x y) (ok : Done k y) : Done k x := by
  obtain ⟨v,small,g⟩ := ok
  exact ⟨v,small,h.trans g⟩

theorem half_even (near : Guard k (even p)) : Small k p := by
  simp only [Guard,even] at near
  unfold Small;omega

theorem half_odd (near : Guard k (odd p)) : Small k p := by
  simp only [Guard,odd] at near
  unfold Small;omega

end CollatzMarks.Uniform
