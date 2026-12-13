import CollatzMarks.Mixed.Switch

/-! When an odd observation is 5 modulo 9, both possible
directions of the adjacent-run switch have explicit checkpoint
entrances. The winning clock may depend on the observation. -/
namespace CollatzMarks.Neighbor
variable {n z p y : ℕ}

/-- A single odd update followed by three halvings. The endpoint
may still be even. -/
theorem entrance (mark : p%12=5) (eq : 3*p+1=8*y) :
    (collatzStep^[4]) p=y := by
  have step : collatzStep p=8*y := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega),eq]
  rw [show 4=3+1 by rfl,Function.iterate_add_apply,Function.iterate_one,step]
  exact halve_pow 3 y

/-- On the left use the integer half. On the right enter at
2z+1, whose first shortcut is 3z+2. -/
theorem fork (odd : z%2=1) (res : z%9=5) :
    (∃ p, p%12=5 ∧ 3*p+5=4*z ∧ Meet z p) ∨
    (∃ p, p%12=5 ∧ 3*p=16*z+7 ∧ Meet z p) := by
  obtain a|b := Mixed.fork z
  · let p := 24*(z/18)+5
    have mark : p%12=5 := by unfold p;omega
    have scale : 3*p+1=8*(z/2) := by unfold p;omega
    have hit : Meet p (z/2) := ⟨4,0,entrance mark scale⟩
    exact .inl ⟨p,mark,by omega,a.trans hit.symm⟩
  let p := 96*(z/18)+29
  have mark : p%12=5 := by unfold p;omega
  have scale : 3*p+1=8*(2*z+1) := by unfold p;omega
  have hit : Meet p (2*z+1) := ⟨4,0,entrance mark scale⟩
  have next : Meet (2*z+1) (3*z+2) :=
    ⟨_,0,(ordinary_shortcut _).trans (PairArrival.head _)⟩
  exact .inr ⟨p,mark,by omega,b.trans (hit.trans next).symm⟩

/-- Every exact first mark of five has a smaller checkpoint
partner. Both candidates depend on the starting number alone. -/
theorem cut5 (mark : n%12=5) (eq : 3*n+1=32*z) (odd : z%2=1) :
    ∃ p<n, p%12=5 ∧ (8*p+13=n ∨ 2*p=n+5) ∧ Meet n p := by
  have step : collatzStep n=32*z := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega),eq]
  have hit : Meet n z := by
    refine ⟨6,0,?_⟩
    rw [show 6=5+1 by rfl,Function.iterate_add_apply,Function.iterate_one,step]
    exact halve_pow 5 z
  rcases fork odd (by omega) with ⟨p,m,e,h⟩|⟨p,m,e,h⟩
  · exact ⟨p,by omega,m,.inl (by omega),hit.trans h⟩
  exact ⟨p,by omega,m,.inr (by omega),hit.trans h⟩

theorem odd_line (line : n%192=53) :
    ∃ p<n, p%12=5 ∧ (8*p+13=n ∨ 2*p=n+5) ∧ Meet n p :=
  cut5 (z:=(3*n+1)/32) (by omega) (by omega) (by omega)

end CollatzMarks.Neighbor
