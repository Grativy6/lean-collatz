import CollatzMarks.Mixed.Terminal

/-! A full language of affine walks has just three target lines.
A shifted target needs a site of the prescribed shape in the band.
The genuine sender and the site need not be the same line. -/
namespace CollatzMarks.Uniform
open Mixed

def Sender (k t : Ray) := ∃ y, Small k y ∧ Up y t
def Site (k t : Ray) := ∃ y, Guard k y ∧ Run y t
def Three (k z : Ray) := Sender k z ∨ (Site k z ∧ Sender k (sw z)) ∨
  (Site k (even z) ∧ Sender k (late z))

variable {k x z p t : Ray}

theorem Ends.done (endpt : Ends x z) : Done k x ↔ Sender k z := by
  simp only [Done,Sender,endpt.meeting]

private theorem agree (h : Ends x z) (g : Up x t) (odd : t.a%2=1) : z=t :=
  h.agree ⟨g,odd⟩ (.id _)

private theorem locate (e : Ends x z) (g : Guard k p) (hit : Link x p)
    (w : Ends (sw p) t) (ok : Sender k t) : Three k z := by
  have a : Ends p z := ⟨e.extend hit,e.2⟩
  have b := w.2
  rcases follow g w.1 with done|direct|⟨u,run,rfl⟩|⟨u,run,rfl⟩
  · exact .inl (e.done.mp (.pull hit done))
  · rw [agree a direct b];exact .inl ok
  · simp only [sw] at b
    rw [agree a (up run) (by omega)]
    exact .inr (.inl ⟨⟨p,g,run⟩,ok⟩)
  · simp only [late] at b
    rw [agree a ((up run).tail (.halve _)) (by omega)]
    exact .inr (.inr ⟨⟨p,g,run⟩,ok⟩)

theorem Ends.classify_from (e : Ends x z) : Once k x ↔ Three k z := by
  constructor
  · rintro (done | ⟨p,g,hit,small⟩)
    · exact .inl (e.done.mp done)
    have hk : 0<x.a := (positive_up e.1).mpr (by have := e.2;omega)
    have hp := hit.positive.mp hk
    have w := closed (x:=sw p) (by simp [sw,hp])
    exact locate e g hit w (w.done.mp small)
  rintro (plain | ⟨⟨p,g,run⟩,y,s,back⟩ | ⟨⟨p,g,run⟩,y,s,back⟩)
  · exact .inl (e.done.mpr plain)
  · exact .inr ⟨p,g,⟨_,e.1,up run⟩,y,s,⟨_,up (raised run),back⟩⟩
  have next := up (raised run)
  rw [show sw (even z)=even (late z) by apply ext <;> simp [sw,even,late] <;> omega] at next
  exact .inr ⟨p,g,⟨_,e.1,(up run).tail (.halve _)⟩,
    y,s,⟨_,next.tail (.halve _),back⟩⟩

theorem Ends.classify (e : Ends k z) : Once k k ↔ Three k z := e.classify_from

/-- The quantifier on the left covers arbitrary strings, with no
ceiling on either the number of switches or the number of steps. -/
theorem classification (pos : 0<k.a) :
    (∃ w, follows k k w=true) ↔ Three k (terminal k) := by
  rw [←(closed pos).classify]
  constructor
  · rintro ⟨_,h⟩;exact extract h
  · intro h
    obtain ⟨w,ok⟩ := h.write
    exact ⟨w,ok.passes⟩

end CollatzMarks.Uniform
