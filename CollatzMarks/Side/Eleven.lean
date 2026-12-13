import CollatzMarks.Side.First
import CollatzMarks.FirstCheckpoint.Walk

/-! The one-step visitor itself grows too large at eleven rises.
Its orbit has a smaller checkpoint ancestor. A 37-shortcut prefix
of that ancestor ends exactly at the old visitor. -/
namespace CollatzMarks.Side
open Thin Reverse Entrance Route
variable {t k : ℕ}

def family (j : ℕ) := 41382810645+2^37*j
def alternate (j : ℕ) := 260358132329948201+864691128455135232*j

/-- The projected start 9257 that survived the first coarse
bound now supplies the actual new visitor. -/
theorem origin (j : ℕ) :
    alternate j=9257+2^16*(input (family j)/729) := by
  unfold alternate input family;omega

theorem selected_eleven (s : selected 11 k t) :
    ∃ j, t=family j := by
  have basic : selected 11 0 t := ⟨s.1,one_dvd _⟩
  have ref : selected 11 0 41382810645 := by unfold selected;decide +kernel
  have same : t%2^37=41382810645 := (select_iff ref).mp basic
  exact ⟨t/2^37,by unfold family;omega⟩

def larger : Line := ⟨1231171548132409344,370705231383852031⟩
def oldGuest : Line := ⟨1776893001870606336,535021729832850773⟩

theorem formulas (j : ℕ) :
    home (family j)+2=larger.value j ∧
    guest 11 (family j)=oldGuest.value j ∧
    alternate j<home (family j) ∧ (alternate j)%12=5 := by
  have s : selected 11 0 (family j) :=
    every_lift (t:=41382810645) (by unfold selected;decide +kernel) j
  have bal := height (run s)
  rw [(top (by decide) s).1] at bal
  unfold turn family at bal
  unfold guest alternate home larger oldGuest Line.value
  unfold family
  dsimp at bal ⊢
  omega

theorem arrival (j : ℕ) :
    (collatzStep^[61]) (alternate j)=oldGuest.value j ∧ oddMoves (alternate j) 61=24 := by
  have eq := path (s:=37) (x:=260358132329948201) (a:=24) (y:=535021729832850773)
    (by decide +kernel) (6291456*j)
  rw [show 2^37*(6291456*j)+260358132329948201=alternate j by unfold alternate;ring,
    show 3^24*(6291456*j)+535021729832850773=oldGuest.value j by
      unfold oldGuest Line.value;dsimp;ring] at eq
  exact eq

theorem replacement (j : ℕ) :
    (collatzStep^[47]) (home (family j))=(collatzStep^[62]) (alternate j) ∧
    oddMoves (alternate j) 62=25 := by
  have s : selected 11 0 (family j) :=
    every_lift (t:=41382810645) (by unfold selected;decide +kernel) j
  obtain ⟨odd,eq⟩ := candidate (by decide) s
  rw [show 20+2*11+5=47 by decide] at eq
  obtain ⟨a,b⟩ := arrival j
  rw [←(formulas j).2.1] at a
  rw [show 62=61+1 by decide,Function.iterate_succ_apply' collatzStep 61,oddMoves,a,b,
    oddUpdate,if_neg (by omega)]
  exact ⟨eq,rfl⟩

end CollatzMarks.Side
