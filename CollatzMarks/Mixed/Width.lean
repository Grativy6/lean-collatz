import CollatzMarks.Mixed.Separation
import CollatzMarks.Mixed.Refinement
import CollatzMarks.Mixed.NoShortcut

/-! How much refinement does the original alphabet need? Split
the parameter q into classes q=m*j+r. Even moduli work. Every odd
modulus leaves the class r=0 unresolved, regardless of its size. -/
namespace CollatzMarks.JumpFamily
open Mixed Uniform

def terminalLine : Ray := ⟨531441,496150⟩
def Covered (m : ℕ) :=
  ∀ r<m, ∃ w, follows (sub m r line) (sub m r line) w=true

private theorem intercept {x y : Ray} (h : Up x y) :
    ∃ j, (shortcut^[j]) x.b=y.b := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | @tail v z _ e ih =>
    obtain ⟨j,hit⟩ := ih
    refine ⟨j+1,?_⟩
    rw [Function.iterate_succ_apply',hit]
    cases e with
    | halve => simp [shortcut,even]
    | turn => simp [shortcut,odd,sw];omega

private theorem line_end : Ends line terminalLine := by
  have value : terminal line=terminalLine := by decide +kernel
  rw [←value]
  exact closed (by decide)

theorem odd_end (m : ℕ) (par : m%2=1) : Ends (sub m 0 line) (sub m 0 terminalLine) := by
  exact ⟨progress m 0 line_end.1,by simp [sub,terminalLine,Nat.mul_mod,par]⟩

private theorem no_site (m : ℕ) :
    ¬Site (sub m 0 line) (sub m 0 terminalLine) := by
  rintro ⟨p,g,run⟩
  have hi := g.2.1
  rcases unroll run with same|⟨v,_,eq,_⟩
  · rw [same] at hi;norm_num [sub,line,terminalLine] at hi
  have := congrArg Ray.b eq
  simp [sub,terminalLine,sw] at this;omega

private theorem no_even_site (m : ℕ) :
    ¬Site (sub m 0 line) (even (sub m 0 terminalLine)) := by
  rintro ⟨p,g,run⟩
  have hi := g.2.1
  rcases unroll run with same|⟨v,u,eq,rfl,part⟩
  · rw [same] at hi;norm_num [sub,line,terminalLine,even] at hi
  have edge := congrArg Ray.b eq
  simp [sub,terminalLine,line,even,odd,sw] at hi edge
  rcases unroll part with rfl | ⟨a,_,bad,_⟩
  · omega
  have := congrArg Ray.b bad
  simp only [sw] at this;omega

theorem no_odd_refinement (m : ℕ) (par : m%2=1) :
    ¬∃ w, follows (sub m 0 line) (sub m 0 line) w=true := by
  rintro ⟨w,ok⟩
  rcases (odd_end m par).classify.mp (extract ok) with ⟨x,small,h⟩ | ⟨g,_⟩ | ⟨g,_⟩
  · obtain ⟨j,hit⟩ := intercept h
    have lt := small.2.1
    simp [sub,line,terminalLine] at lt hit
    exact JumpBarrier.no_shortcut lt j hit
  · exact no_site m g
  · exact no_even_site m g

theorem exact_cost (m : ℕ) (pos : 0<m) : Covered m ↔ m%2=0 := by
  constructor
  · intro h
    by_contra miss
    exact no_odd_refinement m (by omega) (h 0 pos)
  exact fun even r _ => one_bit r even (by decide : 0<line.a) accepted

end CollatzMarks.JumpFamily
