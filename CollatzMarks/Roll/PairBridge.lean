import CollatzMarks.Roll.PrefixCut
import CollatzMarks.Roll.PairReturn

/-! Connect the reduced pair question to RunPair. Demonstrate the
two kinds of witness on an actual member of the old candidate test. -/
namespace CollatzMarks.Roll
open RunPair CollatzMarks.Cycle
open private reachable from CollatzMarks.Thin

theorem restricted : CollatzTarget ↔
    ∀ q : ℕ, Keep q → Meet (18*q+13) (3*q+2) :=
  collatz_iff_pairs.trans pairs_iff

/-- When the single-even exit hits either class, the original
companion is strictly smaller, and the clocks need not be equal. -/
theorem after_single {n q i j t : ℕ} (shape : n%4=3)
    (a : (shortcut^[i]) n = left q)
    (b : (shortcut^[j]) (partner n) = right q) (hit : First q t) :
    Settled n := by
  obtain ⟨small,unit,_⟩ := partner_facts shape
  obtain ⟨u,hu⟩ := reachable n i
  obtain ⟨v,hv⟩ := reachable (partner n) j
  refine Or.inr ⟨partner n,small,by omega,t+u,t+v,?_⟩
  rw [Function.iterate_add_apply,Function.iterate_add_apply,hu,hv,a,b]
  exact hit.1

/-- This excludes an actual single-even exit parameter of a least
failing unit. No bound on the run length or verification interval. -/
theorem forbidden {n q i j : ℕ} (fail : LeastUnitFailure n)
    (a : (shortcut^[i]) n = left q)
    (b : (shortcut^[j]) (partner n) = right q) :
    q%64≠36 ∧ q%128≠19 ∧ ∀ r u : ℕ, Odd u → 55*q+36≠2^(6*r+5)*u := by
  have no {t : ℕ} (first : First q t) : False := by
    rcases after_single fail.mod_four a b first with yes|⟨x,lt,unit,meeting⟩
    · exact fail.bad yes
    · exact fail.no_meeting lt unit meeting
  refine ⟨fun h => no (t:=8) ?_,fun h => no (t:=10) ?_,fun _ _ odd eq => no (scheduled odd eq)⟩
  · rw [show q=64*(q/64)+36 by omega]
    exact hit_eight _
  · rw [show q=128*(q/128)+19 by omega]
    exact hit_ten _

def sample : ℕ := 2850317747499363126271
def sampleQ : ℕ := 4565657895835771843620

set_option maxRecDepth 4096 in
theorem sample_verified :
    Eligible sample ∧ PrefixCut.paired sample ∧
    (shortcut^[11]) sample = left sampleQ ∧
    (shortcut^[10]) (partner sample) = right sampleQ ∧ First sampleQ 8 ∧
    (collatzStep^[29]) sample=(collatzStep^[26]) (partner sample) ∧
    (collatzStep^[30]) sample=(collatzStep^[27]) (partner sample) ∧
    sample < (collatzStep^[30]) sample := by
  have keep : Eligible sample := by
    exact ⟨⟨by decide,by decide,by decide,pass_iff.mp (by decide +kernel)⟩,
      by decide +kernel,by decide⟩
  have direct : First sampleQ 8 := by
    rw [show sampleQ=64*(sampleQ/64)+36 by decide]
    exact hit_eight _
  refine ⟨keep,by decide,by decide +kernel,by decide +kernel,direct,
    by decide +kernel,PrefixCut.times (by decide),by decide +kernel⟩

end CollatzMarks.Roll
