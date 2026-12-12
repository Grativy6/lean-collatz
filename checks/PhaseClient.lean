import CollatzMarks.Mixed.Prefix
import CollatzMarks.Mixed.Order
import CollatzMarks.Mixed.Bypass

/-! Exercise live, early and nontrivially compressed paths. -/
namespace PhaseClient
open CollatzMarks Phase Stitch

theorem familiar (q : ℕ) : Mixed.Lower (262144*q+19455) := by
  exact checked (k:=⟨262144,19455⟩)
    (w:="UUUUUUUUUUUUUUUUUUOTOEOOEOEOOOOO".toList) (by decide +kernel) q

theorem swap (q : ℕ) :
    Back (3*(144*q+123)+2) [.E,.E,.O,.O] (3*(256*q+219)+2) :=
  (example_family q).2.2.2.2

theorem control : ¬Live 15 ∧ Meet 15 7 := by
  have cold : ¬Live 15 := fun h =>
    (by decide : (3^4*1:ℕ)%4≠3) ((read (r:=4) (u:=1) rfl rfl).mp h.2)
  exact ⟨cold,half cold⟩

theorem middle : Route 89 139 105 [(7,0),(0,5)] [139,89,105] := by
  have x : Live 139 := ⟨rfl,(read (r:=2) (u:=35) rfl rfl).mpr rfl⟩
  have y : Live 89 := ⟨rfl,(read (r:=1) (u:=45) rfl rfl).mpr rfl⟩
  have z : Live 105 := ⟨rfl,(read (r:=1) (u:=53) rfl rfl).mpr rfl⟩
  exact .link ⟨by decide,by decide,x⟩ (by unfold Shows;decide +kernel)
    (.link ⟨by decide,by decide,y⟩ (by unfold Shows;decide +kernel)
      (.one ⟨by decide,by decide,z⟩))

theorem select_middle :
    Shows shortcut 139 89 (7,0) ∧ Shows shortcut (3*89+2) (3*105+2) (0,5) := by
  obtain ⟨v,entry,_,a,b⟩ := middle.selected
  change some 89=some v at entry
  cases Option.some.inj entry
  exact ⟨a,b⟩

theorem mixed_failure :
    ¬Shows shortcut 139 105 (7,5) ∧
    ¬Shows shortcut (3*139+2) (3*105+2) (7,5) ∧
    ¬Shows shortcut 139 (3*105+2) (7,5) := by
  unfold Shows
  decide +kernel

#print axioms familiar
#print axioms swap
#print axioms normal
#print axioms select_middle
#print axioms Order.paths
#print axioms Order.forced
#print axioms Order.cannot_erase_all
end PhaseClient
