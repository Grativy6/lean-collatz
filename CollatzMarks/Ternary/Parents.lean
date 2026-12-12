import CollatzMarks.Ternary.NetCount
import CollatzMarks.Ternary.Trits

/-! Short parents of actual remaining candidates. Keep the use of the
convergence floor separate from an unconditional smaller-unit visit. -/
namespace CollatzMarks.TernaryPrice.Count
open Finset

abbrev V := (2:ℕ)^71

def tag (x : ℕ) : Prop :=
  (x%81=10 ∧ (64*x≤81*V+73 ∨ x%243=10 ∨ x%243=91)) ∨ x%729=433 ∨ x%729=604

instance (x : ℕ) : Decidable (tag x) := by unfold tag;infer_instance

def cleared (x : ℕ) : Prop := tag x ∨ extra x=true
instance (x : ℕ) : Decidable (cleared x) := by unfold cleared;infer_instance

/-- Three affine histories, each checked at the base and translated.
Their starting points are positive. They need not all be units. -/
theorem short_parents (k : ℕ) :
    (collatzStep^[10]) (64*k+7)=81*k+10 ∧
    (collatzStep^[15]) (512*k+303)=729*k+433 ∧
    (collatzStep^[15]) (512*k+423)=729*k+604 := by
  have a := ordinary_profile 6 k 7
  have b := ordinary_profile 9 k 303
  have c := ordinary_profile 9 k 423
  rw [show shortcutProfile 6 7=(4,10) by decide] at a
  rw [show shortcutProfile 9 303=(6,433) by decide] at b
  rw [show shortcutProfile 9 423=(6,604) by decide] at c
  exact ⟨a,b,c⟩

private theorem via_parent {x p j : ℕ} (floor : CollatzMarks.Cycle.Floor V)
    (lt : p<x) (pos : 0<p) (kind : p≤V ∨ p%3≠0) (step : (collatzStep^[j]) p=x) :
    RunPair.Settled x := by
  rcases kind with below|unit
  · left
    rw [←step,reachesOne_iterate_iff]
    exact floor p pos below
  · exact .inr ⟨p,lt,unit,0,j,step.symm⟩

theorem settled {x : ℕ} (floor : CollatzMarks.Cycle.Floor V)
    (prior : x ∈ old) (win : cleared x) : RunPair.Settled x := by
  obtain ⟨⟨⟨lo,hi,rem,_⟩,_⟩,_⟩ := Guards.pending_iff.mp (mem_filter.mp prior).1
  rcases win with easy|hit
  · unfold CollatzMarks.Cycle.sweep at hi
    rcases easy with ⟨rz,small⟩|rz|rz
    · let k := x/81
      have eq : x=81*k+10 := by unfold k;omega
      have kind : 64*k+7≤V ∨ (64*k+7)%3≠0 := by
        rcases small with low|yes|yes
        · exact .inl (by omega)
        · exact .inr (by omega)
        · exact .inr (by omega)
      exact via_parent floor (by omega) (by omega) kind ((short_parents k).1.trans eq.symm)
    · let k := x/729
      have eq : x=729*k+433 := by unfold k;omega
      exact via_parent floor (by omega) (by omega) (.inl (by unfold V;omega))
        ((short_parents k).2.1.trans eq.symm)
    · let k := x/729
      have eq : x=729*k+604 := by unfold k;omega
      exact via_parent floor (by omega) (by omega) (.inl (by unfold V;omega))
        ((short_parents k).2.2.trans eq.symm)
  have reader : accepts x 8=true := (unchanged x).mpr (.inr hit)
  exact ((accepts_saving (show x%2=1 by omega)).mp reader).direct.settles

theorem period (floor : CollatzMarks.Cycle.Floor V)
    (tests : ∀ x ∈ old.filter (fun n ↦ ¬cleared n), RunPair.Settled x) {n p : ℕ}
    (hn : 2<n) (hp : 0<p) (ret : (shortcut^[p]) n=n) : 217976794617≤p := by
  apply JointCut.joint_period floor _ hn hp ret
  intro x hx
  by_cases win : cleared x
  · exact settled floor hx win
  exact tests x (mem_filter.mpr ⟨hx,win⟩)

end CollatzMarks.TernaryPrice.Count
