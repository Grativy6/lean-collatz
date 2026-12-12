import CollatzMarks.Mixed.Suffix

/-! The remaining inverse suffix admits a different route to the same
number. O E followed by any run of O's and a switch can be replaced by
E E followed by the same run of O's. -/
namespace CollatzMarks.Phase
open Step

variable {k x y z : ℕ} {w u v : List Step} {m : ℕ}

theorem Back.append (a : Back x u y) (b : Back y v z) : Back x (u++v) z := by
  induction a with
  | nil => exact b
  | even _ ih => exact .even (ih b)
  | odd eq _ ih => exact .odd eq (ih b)

theorem Back.split (h : Back x (u++v) z) : ∃ y, Back x u y ∧ Back y v z := by
  induction u generalizing x with
  | nil => exact ⟨x,.nil _,h⟩
  | cons c u ih =>
    cases h with
    | even h =>
      obtain ⟨y,a,b⟩ := ih h
      exact ⟨y,.even a,b⟩
    | odd eq h =>
      obtain ⟨y,a,b⟩ := ih h
      exact ⟨y,.odd eq a,b⟩

/-- Inverse odd moves commute with the affine map z ↦ 3z+2. -/
theorem Back.commute (h : Back x (List.replicate m O) y) :
    Back (3*x+2) (List.replicate m O) (3*y+2) := by
  induction m generalizing x with
  | zero =>
    rw [List.replicate_zero] at h ⊢
    cases h
    exact .nil _
  | succ m ih =>
    rw [List.replicate_succ] at h ⊢
    cases h with
    | odd eq h => exact .odd (by omega) (ih h)

/-- The local replacement saves the switch. No size or parity assumptions
beyond the validity of the old inverse edges are needed. -/
theorem Back.exchange (h : Back x (O::E::List.replicate m O) y) :
    Back x (E::E::List.replicate m O) (3*y+2) := by
  cases h with
  | @odd _ _ z _ eq h =>
    cases h with
    | even h =>
      have next := h.commute
      rw [show 3*(2*z)+2=2*(2*x) by omega] at next
      exact .even (.even next)

theorem bypass (path : Back (3*x+2) w y) (last : pattern w) :
    ∃ w', w'.length=w.length ∧ Back (3*x+2) w' (3*y+2) := by
  obtain ⟨u,prior,n,rfl⟩ := last
  rcases prior with rfl|⟨p,rfl⟩
  · rw [List.nil_append,List.singleton_append,List.replicate_succ] at path
    cases path with
    | even h => cases h with | odd eq _ => omega
  simp only [List.append_assoc,List.singleton_append] at path
  obtain ⟨z,a,b⟩ := path.split
  exact ⟨p++(E::E::List.replicate (n+1) O),by simp [Nat.add_assoc],a.append b.exchange⟩

/-- Every inverse-only interval between two usable switches can be
shortened. A pointwise alternative may depend on the original input. -/
theorem one_or_done (start : Meet k x) (size : 2≤x) (near : x<2*k)
    (path : Back (3*x+2) w y) (active : 2≤y) (inside : y<2*k) :
    (∃ p>0, p<k ∧ (p=x/2 ∨ p=y/2) ∧ Meet k p) ∨
    (∃ w', w'.length=w.length ∧ Back (3*x+2) w' (3*y+2)) := by
  by_cases live : pattern w
  · exact .inr (bypass path live)
  exact .inl (unnecessary start size near path active inside live)

theorem example_family (q : ℕ) :
    let a := 144*q+123
    let b := 256*q+219
    Live a ∧ Live b ∧ b<2*a ∧ Back (3*a+2) [O,E,O,O] b ∧
      Back (3*a+2) [E,E,O,O] (3*b+2) := by
  let a := 144*q+123
  let b := 256*q+219
  have first : Live a := by
    refine ⟨by unfold a;omega, (read (r:=2) (u:=36*q+31) (by unfold a;ring) (by omega)).mpr ?_⟩
    norm_num;omega
  have second : Live b := by
    refine ⟨by unfold b;omega, (read (r:=2) (u:=64*q+55) (by unfold b;ring) (by omega)).mpr ?_⟩
    norm_num;omega
  have path : Back (3*a+2) [O,E,O,O] b := by
    refine .odd (z:=2*a+1) (by omega) (.even (.odd (z:=384*q+329) ?_ (.odd ?_ (.nil _))))
    all_goals
      unfold a b at *
      omega
  exact ⟨first,second,by omega,path,Back.exchange (m:=2) path⟩

end CollatzMarks.Phase
