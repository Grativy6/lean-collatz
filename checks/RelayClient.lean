import CollatzMarks.Mixed.Obstruction
import CollatzMarks.Mixed.Sample

/-! Exercise the public relay and the two-step handoff on actual paths. -/
namespace RelayClient
open CollatzMarks

def route : Mixed.Relay := ⟨0,0,"UUUUUUUUUUUUUUUUUUOTOEOOEOEOOOOO".toList⟩

theorem positive : route.valid 18 7 1027 19455=true := by decide +kernel

theorem damaged :
    Mixed.Relay.valid 18 7 1027 19455 ⟨0,0,"UUUUUUUUUUUUUUUUUUETOEOOEOEOOOOO".toList⟩
      = false := by decide +kernel

theorem first_route :
    (collatzStep^[35]) 19455=(collatzStep^[6]) 13147 := by
  have hit := Stitch.clocks (q:=0) (r:=3) (u:=3287) (by decide) (by decide)
  exact hit.2.2

theorem second_route :
    (collatzStep^[32]) 805887=(collatzStep^[24]) 679967 := by
  have hit := Stitch.clocks (q:=3) (r:=1) (u:=544589) (by decide) (by decide)
  exact hit.2.2

theorem late (H J floor : ℕ) :
    ∃ q>floor, ReachesOne (262144*q+19455) ∧ Mixed.Lower (262144*q+19455) ∧
      AfterTurn.Clear (262144*q+19455) H J := by
  obtain ⟨q,gt,meet,lower,clear⟩ := Stitch.no_fixed_rectangle (by decide : 0<1) H J floor
  exact ⟨q,gt,meet.reachesOne_iff.mpr ⟨0,rfl⟩,lower,clear⟩

#print axioms late
#print axioms first_route
#print axioms second_route
#print axioms damaged
end RelayClient
