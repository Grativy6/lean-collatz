import CollatzMarks.Mixed.Forward

/-! Compare two guarded switches at the common endpoint of their
ordinary affine walks. All alternatives below hold on the original
lines, before choosing a parameter value. -/
namespace CollatzMarks.Uniform
open Mixed
variable {k x y z u t : Ray}

def Choice (k x y : Ray) :=
  Done k x ∨ Done k (sw x) ∨ Link x y ∨ Link (sw x) (sw y)

private theorem target_sw (h : Guard k y) (run : Run y (sw u))
    (hit : Link x u) (pos : 0<u.b) : Done k x := by
  rcases unroll run with eq|⟨v,p,eq,hp,g⟩
  · rw [eq] at h
    simp only [Guard,sw] at h
    exact ⟨u,by unfold Small;omega,hit⟩
  obtain rfl := sw_inj eq
  rw [hp] at h
  exact ⟨p,half_odd h,hit.trans (Link.of_up (up g)).symm⟩

private theorem target_late (h : Guard k y) (run : Run y (late u))
    (hit : Link x u) : Done k x := by
  rcases unroll run with eq|⟨v,_,eq,_⟩
  · rw [eq] at h
    simp only [Guard,late] at h
    exact ⟨u,by unfold Small;omega,hit⟩
  have := congrArg Ray.b eq
  simp only [sw,late] at this
  omega

private theorem enter (hx : Guard k x) (hy : Guard k y)
    (ahead : Up (sw x) z) (back : Run y z) : Choice k x y := by
  rcases follow hx ahead with done | hit | ⟨u,run,rfl⟩ | ⟨p,run,rfl⟩
  · exact .inl done
  · exact .inr (.inr (.inl ⟨_,hit,up back⟩))
  · exact .inl (target_sw hy back (.of_up (up run)) (by have := run_pos run hx.1;omega))
  exact .inl (target_late hy back (.of_up ((up run).tail (.halve _))))

private theorem halve_at (hx : Guard k x) (hy : Guard k y)
    (ahead : Up (sw x) z) (back : Run y (even z)) : Choice k x y := by
  rcases follow hx ahead with done | hit | ⟨u,run,rfl⟩ | ⟨p,run,rfl⟩
  · exact .inl done
  · exact .inr (.inr (.inl ⟨_,hit,(up back).tail (.halve _)⟩))
  · rcases unroll back with eq|⟨v,_,eq,_⟩
    · rw [eq] at hy
      exact .inr (.inl ⟨_,half_even hy,.of_up ahead⟩)
    have := congrArg Ray.b eq
    simp only [even,sw] at this
    omega
  rw [show even (late p)=sw (even p) by apply ext <;> simp [even,late,sw] <;> omega] at back
  exact .inl (target_sw hy back (.of_up (up run)) (by have := run_pos run hx.1;omega))

private theorem halve_before (hy : Guard k y) (ahead : Up (sw x) z)
    (back : Run y (even u)) (edge : Edge u t) (rest : Up t z) : Choice k x y := by
  cases edge with
  | halve v =>
    obtain ⟨p,eq,hit⟩ := quarter back
    refine .inr (.inl ⟨p,?_,Link.trans ⟨_,ahead,rest⟩ hit.symm⟩)
    rcases eq with rfl|rfl
    · exact half_even hy
    · exact half_odd hy
  | turn v =>
    have run := up (raised back)
    have eq : sw (even (odd v))=even (even (sw v)) := by
      apply ext <;> simp [even,odd,sw] <;> omega
    rw [eq] at run
    exact .inr (.inr (.inr ⟨_,ahead,((run.tail (.halve _)).tail (.halve _)).trans rest⟩))

/-- Remove one of the switches or exhibit a smaller ray at an
intermediate position. This includes varying parity at the inputs. -/
theorem adjacent (hx : Guard k x) (hy : Guard k y)
    (h : Link (sw x) y) : Choice k x y := by
  obtain ⟨z,ahead,back⟩ := h
  rcases run_split back with run | ⟨u,run,tail⟩
  · exact enter hx hy ahead run
  rcases tail.cases_head with rfl|⟨t,e,next⟩
  · exact halve_at hx hy ahead run
  exact halve_before hy ahead run e next

end CollatzMarks.Uniform
