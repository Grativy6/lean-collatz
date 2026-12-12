import CollatzMarks.FirstCheckpoint.Line

/-! Certifying the absence of an earlier hit. Both incoming branches
are tested when they can occur. The only skipped branch in the forward
scan is the one already covered at the preceding time. -/
namespace CollatzMarks.FirstCheckpoint
open Route

variable {mark : Bool} {l x : Line} {h : ℕ}

def oddBranch (test : Line → Bool) (x : Line) :=
  x.stride%2==0 && (x.start%2==1 ||
    (x.stride%3==0 && (x.start%6!=4 || test (parent x))))

def tree (mark : Bool) (l : Line) : ℕ → Line → Bool
  | 0,x => root mark l x
  | h+1,x => root mark l x && (divides 3 x || tall l x (h/2) ||
    (tree mark l h (twice x) && oddBranch (tree mark l h) x))

private theorem odd_case {test : Line → Bool} (ok : oddBranch test x=true)
    (sound : ∀ y, test y=true → Safe mark l y h) (q p : ℕ)
    (small : p<l.value q) (yes : accepts mark p) (j : ℕ) (cap : j≤h)
    (odd : (collatzStep^[j]) p%2≠0)
    (hit : 3*((collatzStep^[j]) p)+1=x.value q) : False := by
  simp only [oddBranch,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨e,par|⟨tri,rest⟩⟩ := ok
  · have := flag e q;omega
  have side := flag (x:=x) (m:=6) (by omega) q
  have testParent := rest.resolve_left (by omega)
  apply sound _ testParent q p small yes j cap
  rw [read_parent tri]
  omega

theorem tree_ok (ok : tree mark l h x=true) : Safe mark l x h := by
  induction h generalizing x with
  | zero =>
    intro q p small yes j cap
    rw [show j=0 by omega,Function.iterate_zero_apply]
    exact root_ok ok p small yes
  | succ h ih =>
    rw [tree,Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true] at ok
    intro q p small yes j cap hit
    obtain ⟨guard,(mult|high)|both⟩ := ok
    · obtain ⟨ge,div⟩ := trapped (read_div mult q) hit
      cases mark with
      | false =>
        have base : below l x=true := by simpa [root] using guard
        exact small.not_ge ((read_le base q).trans ge)
      | true => have := yes rfl;omega
    · exact tall_ok high mark q p small yes j (by omega) hit
    rw [Bool.and_eq_true] at both
    cases j with
    | zero => exact root_ok guard p small yes hit
    | succ j =>
      rw [Function.iterate_succ_apply',collatzStep] at hit
      split at hit
      · rename_i even
        rw [Nat.even_iff] at even
        apply ih both.1 q p small yes j (by omega)
        rw [read_twice];omega
      rename_i odd
      exact odd_case both.2 (fun _ => ih) q p small yes j (by omega)
        (fun e => odd (Nat.even_iff.mpr e)) hit

def other (mark : Bool) (l : Line) (h : ℕ) (x : Line) :=
  root mark l (step x) &&
    if x.start%2=0 then oddBranch (tree mark l h) (step x)
    else tree mark l h (twice (step x))

def SafeAt (mark : Bool) (l x : Line) (q J : ℕ) :=
  ∀ p<l.value q, accepts mark p → ∀ j, j+(if mark then 3 else 0)≤J →
    (collatzStep^[j]) p≠x.value q

/-- Equal parity at a predecessor forces it to be the previous
state. Opposite parity is the new branch which needs a search. -/
theorem forward {q J : ℕ} (prev : SafeAt mark l x q J)
    (cap : J≤h+1+(if mark then 3 else 0)) (even : x.stride%2=0)
    (ok : other mark l h x=true) : SafeAt mark l (step x) q J := by
  rw [other,Bool.and_eq_true] at ok
  intro p small yes j limit meet
  cases j with
  | zero => exact root_ok ok.1 p small yes meet
  | succ j =>
    have par := flag even q
    have now := read_step even q
    rw [Function.iterate_succ_apply',collatzStep] at meet
    rw [collatzStep] at now
    obtain ⟨_,next⟩ := ok
    split at next
    · rename_i side
      rw [if_pos (Nat.even_iff.mpr (par.trans side))] at now
      split at meet
      · rename_i same
        rw [Nat.even_iff] at same
        apply prev p small yes j (by omega)
        omega
      rename_i odd
      exact odd_case next (fun _ => tree_ok) q p small yes j (by omega)
        (fun e => odd (Nat.even_iff.mpr e)) meet
    rename_i side
    rw [if_neg (by rw [Nat.even_iff,par];exact side)] at now
    split at meet
    · rename_i same
      rw [Nat.even_iff] at same
      apply tree_ok next q p small yes j (by omega)
      rw [read_twice];omega
    apply prev p small yes j (by omega)
    omega

end CollatzMarks.FirstCheckpoint
