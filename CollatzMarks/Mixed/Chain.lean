import CollatzMarks.Mixed.Alignment

/-! A finite chain may take arbitrary meetings in either direction
and live forward switches from a prescribed set of sites. Clocks
count only the shortcut meetings, with a zero pair at each switch. -/
namespace CollatzMarks.Phase
open Stitch

inductive Chain (sites : ℕ → Prop) : ℕ → ℕ → Clocks → Prop
  | move {x y c} : Shows shortcut x y c → Chain sites x y c
  | turn {x} : sites x → Live x → Chain sites x (3*x+2) (0,0)
  | connect {x y z a b} : Chain sites x y a → Chain sites y z b →
      Chain sites x z (join a b)

def Reduced (sites : ℕ → Prop) (x y : ℕ) (c : Clocks) :=
  Shows shortcut x y c ∨ ∃ z a b, sites z ∧ Live z ∧
    Shows shortcut x z a ∧ Shows shortcut (3*z+2) y b ∧ c=join a b

variable {sites : ℕ → Prop} {x y z : ℕ} {a b c : Clocks}

theorem Reduced.compose (first : Reduced sites x y a) (second : Reduced sites y z b) :
    Reduced sites x z (join a b) := by
  rcases first with f | ⟨p,u,v,sp,lp,h,g,rfl⟩ <;>
    rcases second with e | ⟨q,w,t,sq,lq,k,m,rfl⟩
  · exact .inl (f.joined e)
  · exact .inr ⟨q,_,_,sq,lq,f.joined k,m,(assoc ..).symm⟩
  · exact .inr ⟨p,_,_,sp,lp,h,g.joined e,assoc ..⟩
  rcases same_clocks lp lq (g.joined k) with left | right
  · exact .inr ⟨q,_,_,sq,lq,h.joined left,m,by simp only [assoc]⟩
  · exact .inr ⟨p,_,_,sp,lp,h,right.joined m,by simp only [assoc]⟩

/-- No bound on the number or heights of the original switches.
The same set of allowed sites suffices for one, with the identical
joined pair. This does not charge for expanding a switch itself. -/
theorem normal : Chain sites x y c ↔ Reduced sites x y c := by
  constructor
  · intro h
    induction h with
    | move f => exact .inl f
    | @turn x ok live => exact .inr ⟨x,(0,0),(0,0),ok,live,rfl,rfl,rfl⟩
    | connect _ _ ih ij => exact ih.compose ij
  rintro (h | ⟨p,u,v,sp,lp,h,g,rfl⟩)
  · exact .move h
  have h' := Chain.connect (.move h) (Chain.turn sp lp)
  rw [show join u (0,0)=u by simp [join]] at h'
  exact h'.connect (.move g)

end CollatzMarks.Phase
