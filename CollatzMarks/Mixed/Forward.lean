import CollatzMarks.Mixed.OddRun

/-! Follow the switched line until a meeting. Only two shapes can
remain unmatched. If a second halving intervenes in the original
line, its whole family can instead use a smaller parent. -/
namespace CollatzMarks.Uniform
open Mixed
variable {x y z k : Ray}

theorem run_pos (h : Run x y) (pos : 2≤x.b) : 2≤y.b := by
  induction h with
  | refl => assumption
  | tail _ e ih =>
    cases e
    simp only [odd,sw] at *
    omega

theorem settled (near : Guard k x) (h : Run x (even (even y))) : Done k x := by
  obtain ⟨p,eq,hit⟩ := quarter h
  have g := Link.of_up (((up h).tail (.halve _)).tail (.halve _))
  refine ⟨p,?_,g.trans hit.symm⟩
  rcases eq with rfl|rfl
  · exact half_even near
  · exact half_odd near

/-- Once a uniform forward walk leaves the two shapes, it has
already joined the unswitched line or afforded its integer half. -/
def Front (k x z : Ray) :=
  Done k x ∨ Up x z ∨ (∃ u, Run x u ∧ z=sw u) ∨
  ∃ p, Run x (even p) ∧ z=late p

theorem Front.step (h : Front k x y) (near : Guard k x) (e : Edge y z) : Front k x z := by
  rcases h with done|direct|⟨u,run,rfl⟩|⟨p,run,rfl⟩
  · exact .inl done
  · exact .inr (.inl (direct.tail e))
  · have parity : u.a%2=0 := by
      have evenA : (sw u).a%2=0 := by generalize sw u=v at e ⊢; cases e <;> simp [even,odd]
      simp only [sw] at evenA;omega
    rcases branch parity with ⟨p,rfl⟩|⟨p,rfl⟩
    · have eq : sw (even p)=even (late p) := by apply ext <;> simp [sw,even,late] <;> omega
      rw [eq] at e
      exact .inr (.inr (.inr ⟨p,run,Edge.unique e (.halve _)⟩))
    · rw [commute] at e
      exact .inr (.inr (.inl ⟨_,run.tail (.turn _),Edge.unique e (.turn _)⟩))
  · have parity : p.a%2=0 := by
      have evenA : (late p).a%2=0 := by generalize late p=v at e ⊢; cases e <;> simp [even,odd]
      simp only [late] at evenA;omega
    rcases branch parity with ⟨q,rfl⟩|⟨q,rfl⟩
    · exact .inl (settled near run)
    have eq : late (odd q)=even (sw q) := by apply ext <;> simp [late,odd,even,sw] <;> omega
    rw [eq] at e
    obtain rfl := Edge.unique e (.halve _)
    exact .inr (.inl (((up run).tail (.halve _)).tail (.turn _)))

theorem follow (near : Guard k x) (h : Up (sw x) z) : Front k x z := by
  induction h with
  | refl => exact .inr (.inr (.inl ⟨x,.refl,rfl⟩))
  | tail _ e ih => exact ih.step near e

end CollatzMarks.Uniform
