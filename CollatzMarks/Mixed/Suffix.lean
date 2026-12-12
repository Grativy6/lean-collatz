import CollatzMarks.Mixed.Language

/-! Between two switches, a surviving terminal state has a specific
suffix. The last nonempty block of E letters has length exactly one,
and there is at least one O after it. -/
namespace CollatzMarks.Phase
open Step

/-- The start of the reverse path is odd. Every O gives an odd value
and every E an even value, regardless of the earlier letters. -/
def oddEnd (w : List Step) := w=[] ∨ ∃ u, w=u++[O]

/-- Strip the trailing O's. There must be exactly one E at that end. -/
def lone (w : List Step) := ∃ u, oddEnd u ∧ ∃ n, w=u++[E]++List.replicate n O

def pattern (w : List Step) := ∃ u, oddEnd u ∧ ∃ n,
    w=u++[E]++List.replicate (n+1) O

private theorem odd_O (w : List Step) : oddEnd (w++[O]) := .inr ⟨w,rfl⟩

private theorem even_E (w : List Step) : ¬oddEnd (w++[E]) := by
  simp [oddEnd]

private theorem lone_E (w : List Step) : lone (w++[E]) ↔ oddEnd w := by
  constructor
  · rintro ⟨u,odd,n,eq⟩
    cases n with
    | zero => rwa [show w=u by simpa using eq]
    | succ n => simp [List.replicate_succ',←List.append_assoc] at eq
  exact fun h => ⟨w,h,0,by simp⟩

private theorem lone_O (w : List Step) : lone (w++[O]) ↔ lone w := by
  constructor
  · rintro ⟨u,odd,n,eq⟩
    cases n with
    | zero => simp at eq
    | succ n =>
      exact ⟨u,odd,n,by simpa [List.replicate_succ',←List.append_assoc] using eq⟩
  rintro ⟨u,odd,n,rfl⟩
  exact ⟨u,odd,n+1,by simp [List.replicate_succ']⟩

theorem reading (w : List Step) :
    ((run (true,false) w).1=true ↔ oddEnd w) ∧
    ((run (true,false) w).2=true ↔ lone w) := by
  induction w using List.reverseRecOn with
  | nil => simp [run,oddEnd,lone]
  | append_singleton w letter ih =>
    have step : run (true,false) (w++[letter])=act (run (true,false) w) letter := by
      simp [run]
    rw [step]
    cases letter with
    | E => exact ⟨iff_of_false (by simp [act]) (even_E _),ih.1.trans (lone_E w).symm⟩
    | O => exact ⟨iff_of_true rfl (odd_O w),ih.2.trans (lone_O w).symm⟩

theorem suffix (w : List Step) : after w=true ↔ pattern w := by
  rw [after,ready,Bool.and_eq_true,(reading w).1,(reading w).2]
  constructor
  · rintro ⟨tail,u,odd,n,eq⟩
    cases n with
    | zero =>
      simp only [List.replicate_zero,List.append_nil] at eq
      exact (even_E u (eq ▸ tail)).elim
    | succ n => exact ⟨u,odd,n,eq⟩
  rintro ⟨u,odd,n,rfl⟩
  exact ⟨by rw [List.replicate_succ',←List.append_assoc];apply odd_O, u,odd,n+1,rfl⟩

/-- Exactly when the second state passes the local live test, given
a legal inverse walk starting just after a live switch. -/
theorem criterion {x y : ℕ} {w : List Step} (first : Live x)
    (path : Back (3*x+2) w y) : Live y ↔ pattern w :=
  (after_iff first path).symm.trans (suffix w)

theorem unnecessary {k x y : ℕ} {w : List Step}
    (start : Meet k x) (size : 2≤x) (near : x<2*k)
    (path : Back (3*x+2) w y) (active : 2≤y) (inside : y<2*k) (miss : ¬pattern w) :
    ∃ p>0, p<k ∧ (p=x/2 ∨ p=y/2) ∧ Meet k p :=
  collapse start size near path active inside (Bool.eq_false_iff.mpr (mt (suffix w).mp miss))

end CollatzMarks.Phase
