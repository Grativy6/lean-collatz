import CollatzMarks.Shortcut

/-! Build a dyadic subprogression of simultaneously meeting pairs.
The parameter may vary. Every member of the output progression uses
the same two ordinary clocks. -/
namespace CollatzMarks.PairMap

def Strip (A B x y : ℕ) : Prop :=
  ∃ a h i j : ℕ, ∀ t : ℕ,
    (collatzStep^[i]) (A*(a+2^h*t)+x)=(collatzStep^[j]) (B*(a+2^h*t)+y)

theorem Strip.symm {A B x y : ℕ} (ok : Strip A B x y) : Strip B A y x := by
  obtain ⟨a,h,i,j,go⟩ := ok
  exact ⟨a,h,j,i,fun t => (go t).symm⟩

/-- At either parity one consumed input bit pays for a halving.
Odd inputs first spend the ordinary tripling operation. -/
private theorem one (A x k t : ℕ) :
    (collatzStep^[1+oddUpdate (A*k+x)]) (A*(k+2*t)+x) =
      shortcutGain (A*k+x)*A*t+shortcut (A*k+x) := by
  have eq : A*(k+2*t)+x=2*A*t+(A*k+x) := by ring
  have same : oddUpdate (2*A*t+(A*k+x))=oddUpdate (A*k+x) := by
    rw [Nat.mul_assoc]
    unfold oddUpdate
    split_ifs <;> omega
  rw [eq,←same,ordinary_shortcut,shortcut_affine]

/-- Pass back from a chosen bit to the original pair. -/
theorem pull {A B x y : ℕ} (k : ℕ)
    (tail : Strip (shortcutGain (A*k+x)*A) (shortcutGain (B*k+y)*B)
       (shortcut (A*k+x)) (shortcut (B*k+y))) : Strip A B x y := by
  obtain ⟨a,h,i,j,go⟩ := tail
  refine ⟨k+2*a,h+1,i+(1+oddUpdate (A*k+x)),j+(1+oddUpdate (B*k+y)),?_⟩
  intro t
  rw [show k+2*a+2^(h+1)*t=k+2*(a+2^h*t) by rw [pow_succ];ring,
    Function.iterate_add_apply,Function.iterate_add_apply collatzStep j,one,one,go]

theorem select (m y : ℕ) (odd : m%2=1) :
    ∃ k : ℕ, k≤1 ∧ (m*k+y)%2=0 := by
  by_cases e : y%2=0
  · exact ⟨0,by decide,by simpa using e⟩
  exact ⟨1,le_rfl,by rw [Nat.mul_one];omega⟩

theorem half {x : ℕ} (even : x%2=0) :
    shortcutGain x=1 ∧ 2*shortcut x=x := by
  simp only [shortcutGain,shortcut,if_pos even]
  exact ⟨trivial,by omega⟩

theorem triple {x : ℕ} (odd : x%2≠0) :
    shortcutGain x=3 ∧ 2*shortcut x=3*x+1 := by
  simp only [shortcutGain,shortcut,if_neg odd]
  exact ⟨trivial,by omega⟩

/-- In the equal-slope case the gap is g. In the three-to-one case
the intercept difference is c. The integer ranks 4g+1 and 2c let
the two transitions call each other without a time cutoff. -/
theorem two_shapes (N : ℕ) :
    (∀ m y g : ℕ, m%2=1 → 4*g+1=N → Strip m m (y+g) y) ∧
    (∀ m y c : ℕ, m%2=1 → 0<c → 2*c=N → Strip (3*m) m (3*y+c) y) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    constructor
    · intro m y g odd rank
      by_cases done : g=0
      · subst g
        exact ⟨0,0,0,0,fun _ => rfl⟩
      obtain ⟨k,_,even⟩ := select m y odd
      apply pull k
      obtain ⟨right,hr⟩ := half even
      rw [right,one_mul]
      by_cases left : (m*k+(y+g))%2=0
      · obtain ⟨a,ha⟩ := half left
        rw [a,one_mul,show shortcut (m*k+(y+g))=shortcut (m*k+y)+g/2 by omega]
        exact (ih (4*(g/2)+1) (by omega)).1 _ _ _ odd rfl
      obtain ⟨a,ha⟩ := triple left
      let c := (3*g+1)/2
      have eq : shortcut (m*k+(y+g))=3*shortcut (m*k+y)+c := by unfold c;omega
      rw [a,eq]
      exact (ih (2*c) (by unfold c;omega)).2 _ _ _ odd (by unfold c;omega) rfl
    intro m y c odd pos rank
    obtain ⟨k,_,even⟩ := select (3*m) (3*y+c) (by omega)
    apply pull k
    obtain ⟨a,ha⟩ := half even
    have eq : 3*m*k+(3*y+c)=3*(m*k+y)+c := by ring
    rw [a,one_mul]
    by_cases right : (m*k+y)%2=0
    · obtain ⟨b,hb⟩ := half right
      rw [b,one_mul,show shortcut (3*m*k+(3*y+c))=3*shortcut (m*k+y)+c/2 by omega]
      exact (ih (2*(c/2)) (by omega)).2 _ _ _ odd (by omega) rfl
    obtain ⟨b,hb⟩ := triple right
    rw [b,show shortcut (3*m*k+(3*y+c))=shortcut (m*k+y)+c/2 by omega]
    exact (ih (4*(c/2)+1) (by omega)).1 _ _ _ (by omega) rfl

theorem parallel {m : ℕ} (odd : m%2=1) (x y : ℕ) : Strip m m x y := by
  rcases le_total y x with le|le
  · obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le le
    exact (two_shapes (4*g+1)).1 _ _ _ odd rfl
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le le
  exact ((two_shapes (4*g+1)).1 _ _ _ odd rfl).symm

end CollatzMarks.PairMap
