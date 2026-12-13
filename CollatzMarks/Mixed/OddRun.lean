import CollatzMarks.Mixed.Rays

/-! A uniform run of odd updates admits a parent whenever its final
value is odd. If it ends at a multiple of four, the parent's line
connects to the quarter of that final value. -/
namespace CollatzMarks.Uniform
open Mixed
variable {k x y z p : Ray}

theorem odd_inj (h : odd x=odd y) : x=y := by
  have ha := congrArg Ray.a h
  have hb := congrArg Ray.b h
  simp only [odd] at ha hb
  exact ext (by omega) (by omega)

theorem sw_inj (h : sw x=sw y) : x=y := by
  have ha := congrArg Ray.a h
  have hb := congrArg Ray.b h
  simp only [sw] at ha hb
  exact ext (by omega) (by omega)

theorem commute (x : Ray) : sw (odd x)=odd (sw x) := by
  apply ext <;> simp [sw,odd] <;> omega

theorem up (h : Run x y) : Up x y := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => cases e;exact ih.tail (.turn _)

theorem raised (h : Run x y) : Run (sw x) (sw y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    cases e
    rw [commute] at ih
    exact ih.tail (.turn _)

theorem parents (h : Run x (odd y)) : ∃ p, x=odd p ∧ Run p y := by
  generalize eq : odd y=z at h
  induction h generalizing y with
  | refl => exact ⟨y,eq.symm,.refl⟩
  | tail _ e ih =>
    cases e with
    | turn u =>
      have ha := congrArg Ray.a eq
      have hb := congrArg Ray.b eq
      simp only [odd,sw] at ha hb
      obtain ⟨v,rfl⟩ := odd_split (x:=u) (by omega) (by omega)
      rw [commute] at eq
      obtain rfl := odd_inj eq
      obtain ⟨p,hp,g⟩ := ih rfl
      exact ⟨p,hp,g.tail (.turn _)⟩

theorem unroll (h : Run x y) :
    x=y ∨ ∃ z p, y=sw z ∧ x=odd p ∧ Run p z := by
  rcases h.cases_tail with eq|⟨_,a,e⟩
  · exact .inl eq.symm
  cases e with
  | turn z =>
    obtain ⟨p,hp,g⟩ := parents a
    exact .inr ⟨z,p,rfl,hp,g⟩

theorem quarter (h : Run x (even (even y))) :
    ∃ p, (x=even p ∨ x=odd p) ∧ Link p y := by
  rcases unroll h with eq|⟨z,p,eq,hp,run⟩
  · exact ⟨_,.inl eq,.edge (.halve _)⟩
  have ha := congrArg Ray.a eq
  have hb := congrArg Ray.b eq
  simp only [even,sw] at ha hb
  obtain ⟨v,rfl⟩ := even_split (x:=z) (by omega) (by omega)
  simp only [even] at ha hb
  obtain ⟨w,rfl⟩ := odd_split (x:=v) (by omega) (by omega)
  simp only [odd] at ha hb
  have last : sw w=y := ext (by simp [sw];omega) (by simp [sw];omega)
  refine ⟨p,.inr hp,.of_up ?_⟩
  exact ((up run).tail (.halve _)).tail (last ▸ Edge.turn w)

theorem run_split (h : Up x z) : Run x z ∨ ∃ u, Run x (even u) ∧ Up u z := by
  induction h with
  | refl => exact .inl .refl
  | tail _ e ih =>
    rcases ih with run | ⟨u,a,b⟩
    · cases e with
      | halve u => exact .inr ⟨_,run,.refl⟩
      | turn u => exact .inl (run.tail (.turn u))
    exact .inr ⟨u,a,b.tail e⟩

end CollatzMarks.Uniform
