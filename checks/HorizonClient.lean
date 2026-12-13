import CollatzMarks.LocalFloor.Exit

/-! A clock proof can be useful after every price has passed.
Here is the first repeat count where it adds an entire child
at the moment all its defining bits become available. -/
namespace HorizonClient
open CollatzMarks LocalFloor Climbs

def index25 := 86175813079561938674288484
def number := Home.root index25
def partner := 221108566676619862099361789
def meeting := 929335095667032069459748299153790

theorem contrast :
    ¬passes 84 (Home.root 5454041604629658213975908) ∧ passes 87 number := by
  exact ⟨fun h => (by decide : ¬25≤24)
      ((threshold (by decide : 4≤24) (t:=5454041604629658213975908)
        (by unfold Home.test;decide +kernel)).mp h),
    (threshold (t:=index25) (by decide : 4≤25) (by unfold Home.test;decide +kernel)).mpr le_rfl⟩

theorem starts_at_25 :
    number∈grid 87 ∧ number∉net 87 := by
  have hit : Home.test 25 12 index25 := by unfold Home.test;decide +kernel
  have h := passes_yet_met (by decide : 25≤25) hit
  have yes : number∈grid 87 :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide +kernel),h.1,h.2.1⟩
  exact ⟨yes,fun other => (keep.mp other).2 ((retained_tag (by decide) hit).mpr (by decide))⟩

set_option maxRecDepth 4096 in
theorem ordinary :
    partner<number ∧ partner%12=5 ∧ (collatzStep^[159]) number=meeting ∧
      (collatzStep^[115]) partner=meeting := by decide +kernel

example : (net 352).card+gain352=retained352 := by rw [after];decide +kernel
example : (net 352).card<(grid 352).card := by rw [after,census];decide +kernel

#print axioms starts_at_25
#print axioms ordinary
#print axioms CollatzMarks.LocalFloor.checkpoint_target
#print axioms CollatzMarks.LocalFloor.after
end HorizonClient
