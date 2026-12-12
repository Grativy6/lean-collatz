import CollatzMarks.Mixed.Adjacent

/-! The accepted language needs at most one guarded switch. This
module extracts the two possible shapes from an arbitrary checked
word, without changing a slope, residue or parameter domain. -/
namespace CollatzMarks.Uniform
open Mixed
variable {x y z p k : Ray} {w : List Char} {c : Char}

def Once (k x : Ray) :=
  Done k x ∨ ∃ p, Guard k p ∧ Link x p ∧ Done k (sw p)

theorem Once.pull (h : Link x y) (g : Once k y) : Once k x := by
  rcases g with done|⟨v,ok,hit,small⟩
  · exact .inl (.pull h done)
  exact .inr ⟨v,ok,h.trans hit,small⟩

theorem Once.prepend (h : Guard k x) (g : Once k (sw x)) : Once k x := by
  rcases g with done|⟨y,ok,hit,small⟩
  · exact .inr ⟨x,h,.id x,done⟩
  rcases adjacent h ok hit with a|a|a|a
  · exact .inl a
  · exact .inr ⟨x,h,.id x,a⟩
  · exact .inr ⟨y,ok,a,small⟩
  · exact .inr ⟨x,h,.id x,.pull a small⟩

theorem undo_odd (k p : Ray) : move k (sw p) 'O'=some (odd p) := by
  simp [move,odd,sw]
  omega

theorem Edge.inverse (k : Ray) (h : Edge x y) :
    ∃ c, (c='E' ∨ c='O') ∧ move k y c=some x := by
  cases h with
  | halve p => exact ⟨'E',.inl rfl,rfl⟩
  | turn p => exact ⟨'O',.inr rfl,undo_odd k p⟩

theorem step_cases (h : move k x c=some y) :
    Link x y ∨ (Guard k x ∧ y=sw x) := by
  by_cases f : c='U'
  · subst c
    have ha : x.a%2=0 := by
      by_contra ne
      simp [move,ne] at h
    rcases branch ha with ⟨p,rfl⟩|⟨p,rfl⟩
    · rw [(Edge.halve p).forward] at h
      cases Option.some.inj h
      exact .inl (.edge (.halve _))
    · rw [(Edge.turn p).forward] at h
      cases Option.some.inj h
      exact .inl (.edge (.turn _))
  by_cases b : c='E'
  · subst c
    change some (even x)=some y at h
    cases Option.some.inj h
    exact .inl (Link.edge (.halve _)).symm
  by_cases r : c='O'
  · subst c
    have ha : x.a%3=0 ∧ x.b%3=2 := by
      by_contra ne
      simp [move,ne] at h
    obtain ⟨p,rfl⟩ := shift_split ha.1 ha.2
    rw [undo_odd] at h
    cases Option.some.inj h
    exact .inl (Link.edge (.turn _)).symm
  simp only [move,if_neg f,if_neg b,if_neg r] at h
  split_ifs at h
  · exact .inr ⟨by assumption, (Option.some.inj h).symm⟩

theorem extract (h : follows k x w=true) : Once k x := by
  induction w generalizing x with
  | nil =>
    rw [follows,decide_eq_true_eq] at h
    exact .inl ⟨x,h,.id x⟩
  | cons v w ih =>
    rw [follows] at h
    split at h
    · contradiction
    rename_i y go
    rcases step_cases go with meet | ⟨guard,rfl⟩
    · exact .pull meet (ih h)
    · exact .prepend guard (ih h)

end CollatzMarks.Uniform
