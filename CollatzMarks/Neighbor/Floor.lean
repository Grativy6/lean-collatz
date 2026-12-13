import CollatzMarks.Neighbor.Switch

/-! The earlier argument constructs a direct checkpoint ancestor.
Allowing a meeting after the observation reduces the universal
factor on positive inputs from sixteen to eight. -/
namespace CollatzMarks.Neighbor
open private finds_two_mod_three from CollatzMarks.Ancestry
variable {n x z : ℕ}

theorem small_odd (odd : z%2=1) (unit : z%3=2) :
    ∃ p, p%12=5 ∧ Meet z p ∧ 3*(p+1)≤16*z+10 := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    rcases (show z%9=2 ∨ z%9=5 ∨ z%9=8 by omega) with a|a|a
    · let p := 24*(z/9)+5
      have tag : p%12=5 := by unfold p;omega
      have eq : 3*p+1=8*z := by unfold p;omega
      exact ⟨p,tag,⟨0,4,(entrance tag eq).symm⟩,by omega⟩
    · rcases fork odd a with ⟨p,tag,e,hit⟩|⟨p,tag,e,hit⟩ <;>
        exact ⟨p,tag,hit,by omega⟩
    let y := 6*(z/9)+5
    have lt : y<z := by unfold y;omega
    have hit : Meet z y := by
      have eq : collatzStep y=2*z := by
        rw [collatzStep,if_neg (by rw [Nat.even_iff];unfold y;omega)]
        unfold y;omega
      exact ⟨0,2,by rw [Function.iterate_zero_apply,show 2=1+1 by rfl,
        Function.iterate_succ_apply',Function.iterate_one,eq];exact (halve_pow 1 z).symm⟩
    obtain ⟨p,tag,there,low⟩ := ih y lt (by unfold y;omega) (by unfold y;omega)
    exact ⟨p,tag,hit.trans there,by omega⟩

/-- A positive input always has a meeting with a checkpoint
below eight times its successor, without assuming convergence. -/
theorem checkpoint (x : ℕ) (pos : 0<x) :
    ∃ p, p%12=5 ∧ Meet x p ∧ p+1 ≤ 8*(x+1) := by
  obtain ⟨j,h⟩|⟨j,z,hit,odd,m,size⟩ := finds_two_mod_three x pos
  · exact ⟨5,by decide,⟨j,5,h.trans (by decide)⟩,by omega⟩
  obtain ⟨p,tag,there,low⟩ := small_odd odd m
  exact ⟨p,tag,Meet.trans (y:=z) ⟨j,0,hit⟩ there,by omega⟩

theorem floor (bad : LeastFailingReturn n) (pos : 0<x) (hit : Meet n x) :
    n+1 ≤ 8*(x+1) := by
  obtain ⟨p,tag,there,low⟩ := checkpoint x pos
  have le : n≤p := le_of_not_gt fun lt => bad.no_smaller_meeting lt tag (hit.trans there)
  omega

theorem even_line (line : n%192=149) :
    ∃ p<n, p%12=5 ∧ Meet n p := by
  let y := (3*n+1)/64
  have step : collatzStep n=64*y := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)];unfold y;omega
  have hit : Meet n y := by
    refine ⟨7,0,?_⟩
    rw [show 7=6+1 by rfl,Function.iterate_add_apply,Function.iterate_one,step]
    exact halve_pow 6 y
  obtain ⟨p,tag,there,low⟩ := checkpoint y (by unfold y;omega)
  have bound : 8*(y+1) ≤ n := by unfold y;omega
  exact ⟨p,by omega,tag,hit.trans there⟩

theorem all53 (line : n%96=53) : ∃ p<n, p%12=5 ∧ Meet n p := by
  rcases (show n%192=53 ∨ n%192=149 by omega) with a|a
  · obtain ⟨p,low,tag,_,h⟩ := odd_line a
    exact ⟨p,low,tag,h⟩
  exact even_line a

theorem no53 (bad : LeastFailingReturn n) : n%96≠53 := by
  intro rem
  obtain ⟨p,low,tag,hit⟩ := all53 rem
  exact bad.no_smaller_meeting low tag hit

theorem two_marks (bad : LeastFailingReturn n) {k m : ℕ}
    (hs : History 3 n [k] m) : k=2 ∨ k=3 := by
  rcases bad.first_cut_choices hs with h|h|h
  · exact .inl h
  · exact .inr h
  subst k
  have e : 3*n+1=32*m := by
    cases hs with
    | cons _ _ eq tail => cases tail;exact eq
  exact (no53 bad (by have := bad.at_five;omega)).elim

end CollatzMarks.Neighbor
