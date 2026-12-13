import CollatzMarks.Mixed.Exhaust

/-! A J can only add a new possibility at an odd-stride terminal.
Even there, another T or another J cannot create a fourth target. -/
namespace CollatzMarks.Uniform
open Mixed
open private target_sw from CollatzMarks.Mixed.Adjacent

variable {k x y z p : Ray} {w : List Char}

def Extended (k x : Ray) :=
  Once k x ∨ ∃ z, Ends x z ∧ Jump.ready k z ∧ Sender k (late z)

private theorem less (ok : Jump.ready k (late p)) : Small k p := by
  simp only [Jump.ready,late] at ok
  unfold Small;omega

private theorem shape (ok : Jump.ready k x) :
    ∃ p, x=late p ∧ Small k p := by
  unfold Jump.ready at ok
  have eq : x=late ⟨x.a/3,x.b/3⟩ := ext (by simp [late];omega) (by simp [late];omega)
  exact ⟨_,eq,less (eq ▸ ok)⟩

private theorem fixed_bit (ok : Jump.ready k x) (uniform : x.a%2=0) :
    Done k x ∨ Link x (late x) := by
  obtain ⟨p,rfl,cheap⟩ := shape ok
  simp only [late] at uniform
  rcases branch (x:=p) (by omega) with ⟨t,rfl⟩|⟨t,rfl⟩
  · obtain ⟨v,h⟩ := odd_split (x:=late (even t)) (by simp [late,even];omega)
      (by simp [late,even];omega)
    rw [h,show late (odd v)=even (sw v) by apply ext <;> simp [late,even,sw,odd] <;> omega]
    exact .inr ⟨sw v,.single (.turn v),.single (.halve _)⟩
  rw [show late (odd t)=even (sw t) by apply ext <;> simp [late,even,sw,odd] <;> omega]
  exact .inl ⟨_,cheap,sw t,.single (.halve _),.single (.turn t)⟩

theorem Extended.pull (h : Link x y) (g : Extended k y) : Extended k x := by
  rcases g with a|⟨z,e,b,c⟩
  · exact .inl (.pull h a)
  exact .inr ⟨z,⟨e.extend h.symm,e.2⟩,b,c⟩

theorem Extended.turn (guard : Guard k x) (g : Extended k (sw x)) :
    Extended k x := by
  rcases g with a|⟨z,e,b,c⟩
  · exact .inl (.prepend guard a)
  rcases follow guard e.1 with a|hit|⟨u,_,rfl⟩|⟨u,run,rfl⟩
  · exact .inl (.inl a)
  · exact .inr ⟨z,⟨hit,e.2⟩,b,c⟩
  · simp only [Jump.ready,sw] at b;omega
  · exact .inl (.inl ⟨u,less b,.of_up ((up run).tail (.halve _))⟩)

/-- After jumping at the terminal z, a switch at a site of 3z+1
would already supply a smaller sender on the original side. -/
private theorem no_second (ok : Jump.ready k x) (h : Three k (late x)) :
    Done k x ∨ Sender k (late x) := by
  rcases h with small|⟨⟨y,g,run⟩,_⟩|⟨⟨y,g,run⟩,_⟩
  · exact .inr small
  · rcases unroll run with rfl|⟨v,_,bad,_⟩
    · exact .inl ⟨x,by simp only [Guard,late] at g;unfold Small;omega,.id _⟩
    have := congrArg Ray.b bad
    simp only [late,sw] at this;omega
  rw [show even (late x)=sw (even x) by apply ext <;> simp [even,sw,late] <;> omega] at run
  exact .inl (target_sw g run (Link.edge (.halve _)).symm
    (by unfold Jump.ready at ok;simp only [even];omega))

theorem Extended.jump (ok : Jump.ready k x) (g : Extended k (late x)) :
    Extended k x := by
  by_cases fixed : x.a%2=0
  · rcases fixed_bit ok fixed with done|hit
    · exact .inl (.inl done)
    exact .pull hit g
  have last : Ends (late x) (late x) := ⟨.refl,by simp only [late];omega⟩
  rcases g with result | ⟨z,e,ready,_⟩
  · rcases no_second ok (last.classify_from.mp result) with done|hit
    · exact .inl (.inl done)
    exact .inr ⟨x,⟨.refl,by omega⟩,ok,hit⟩
  obtain rfl := last.agree e (.id _)
  exact .inl (.inl ⟨x,less ready,.id _⟩)

theorem from_script (ok : Jump.accepts k x w=true) : Extended k x := by
  induction w generalizing x with
  | nil => exact .inl (extract (w:=[]) ok)
  | cons c w ih =>
    rw [Jump.accepts] at ok
    split at ok
    · rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      exact .jump ok.1 (ih (x:=late x) ok.2)
    split at ok
    · rename_i y edge
      rcases step_cases edge with hit|⟨guard,rfl⟩
      · exact .pull hit (ih ok)
      · exact .turn guard (ih ok)
    contradiction

end CollatzMarks.Uniform
