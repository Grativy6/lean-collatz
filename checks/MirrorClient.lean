import CollatzMarks.Mirror.Screen

/-! Direct client of the ordinary first-meeting certificate. -/
namespace MirrorClient
open CollatzMarks CollatzMarks.Mirror CollatzMarks.Reverse

def n := 271809883885237192208694825323623
def u := 257468847472176626125625509281791
def p := 228861197753045889889444897139369

theorem pair :
    minimumAt n u 175 73 (fun _ => True) ∧ minimumAt n p 180 75 (fun a => a%12=5) :=
  sharp .kept 0

theorem limits :
    (∀ x t, x<n → fresh n x 51 t → 73≤oddMoves x t) ∧
    (∀ x t, x<n → x%12=5 → fresh n x 51 t → 75≤oddMoves x t) :=
  ⟨fun x t smaller => pair.1.2.2.2.2 x t smaller trivial,pair.2.2.2.2.2⟩

set_option maxRecDepth 8000 in
theorem check_clocks :
    p%12=5 ∧ u%12=11 ∧ n%6561=6193 ∧
    (collatzStep^[5]) p=u ∧ (collatzStep^[51]) n=3431758560985116880874794012343935840 ∧
    (collatzStep^[175]) u=(collatzStep^[51]) n ∧
    (collatzStep^[180]) p=(collatzStep^[51]) n ∧ oddMoves u 175=73 ∧ oddMoves p 180=75 := by
  decide +kernel

theorem earlier :
    ∃ q, Exit.start q=n ∧ Cluster.retained 17 q ∧ ¬Wide.entered q ∧
      APath.Ends (Exit.start q) ∧ ¬APath.Ever q := by
  apply admits (z:=0)
  decide +kernel

#print axioms pair
#print axioms limits
#print axioms check_clocks
#print axioms earlier
#print axioms useful
#print axioms remaining

end MirrorClient
