import CollatzMarks.Neighbor.Route
import CollatzMarks.Neighbor.Census

/-! A small collection of conditional routes. Each record lists
a binary modulus, a ternary modulus, a residue, and three words.
The stem reaches x. The last two words take the branches starting
from floor(x/2) and 2x+1 to smaller checkpoints. -/
namespace CollatzMarks.Neighbor
open LocalFloor

def plans : List Plan :=
  [⟨512,3,1241,"FFFFFFFF","OEEEOEO","OEO"⟩,
   ⟨1024,3,257,"FFFFFFFFF","OEO","EEO"⟩,
   ⟨64,243,3089,"FFFFF","OEEEO","EEOOEOOOEO"⟩,
   ⟨64,729,4817,"FFFFF","OEEEO","EEOOEOOOOEO"⟩,
   ⟨256,243,38081,"FFFFFFF","OEO","OEEEOOEOOOEO"⟩,
   ⟨512,243,47801,"FFFFFFFF","OEEEO","EEOOEOOEOOOEO"⟩,
   ⟨64,2187,61841,"FFFFF","OEEEO","EEOEEOOOOOOEO"⟩,
   ⟨64,2187,113681,"FFFFF","OEEEO","EEOOEOOOOEOEO"⟩,
   ⟨64,2187,4433,"FFFFF","OEOEO","OEEEOEOOOOOEO"⟩,
   ⟨64,2187,139601,"FFFFF","OEEEO","EEOOEOOOOOEEO"⟩,
   ⟨64,2187,103121,"FFFFF","OEOEOEO","EEOOEOEOOOOEO"⟩,
   ⟨64,2187,30737,"FFFFF","OEEEO","EEOOEOOOOOEO"⟩,
   ⟨256,729,86465,"FFFFFFF","OEO","OEEEOOEOOOOEO"⟩,
   ⟨512,729,33977,"FFFFFFFF","OEEEO","EEOOEOOEOOOOEO"⟩,
   ⟨2048,243,78905,"FFFFFFFFFF","OEO","OEEEOOEOOEOOOEO"⟩,
   ⟨256,2187,558017,"FFFFFFF","OEO","OEEEOOEOEOOOOEO"⟩,
   ⟨256,2187,65729,"FFFFFFF","OEO","OEEEOOEOOOOOEO"⟩,
   ⟨256,2187,376769,"FFFFFFF","OEO","OEEEOEEOOOOOOEO"⟩,
   ⟨256,2187,148673,"FFFFFFF","OEO","OEEEOOEOOOOEOEO"⟩,
   ⟨256,2187,179393,"FFFFFFF","OEO","OEOEEEOEOOOOOEO"⟩,
   ⟨256,2187,314561,"FFFFFFF","OEO","OEEEOOEOOOOOEEO"⟩,
   ⟨512,2187,505529,"FFFFFFFF","OEEEO","EEOOEOOEOEOOOOEO"⟩,
   ⟨512,2187,573113,"FFFFFFFF","OEEEO","EEOOEOOEOOOOOEO"⟩,
   ⟨512,2187,324281,"FFFFFFFF","OEEEO","EEOOEOEEOOOOOOEO"⟩,
   ⟨512,2187,656057,"FFFFFFFF","OEEEO","EEOOEOOEOOOOEOEO"⟩,
   ⟨512,2187,821945,"FFFFFFFF","OEEEO","EEOOEOOEOOOOOEEO"⟩,
   ⟨2048,729,687161,"FFFFFFFFFF","OEO","OEEEOOEOOEOOOOEO"⟩,
   ⟨2048,2187,785465,"FFFFFFFFFF","OEO","OEEEOOEOOEOEOOOOEO"⟩,
   ⟨2048,2187,853049,"FFFFFFFFFF","OEO","OEEEOOEOOEOOOOOEO"⟩,
   ⟨2048,2187,2843705,"FFFFFFFFFF","OEO","OEEEOOEOEEOOOOOOEO"⟩,
   ⟨2048,2187,3175481,"FFFFFFFFFF","OEO","OEEEOOEOOEOOOOEOEO"⟩,
   ⟨2048,2187,3341369,"FFFFFFFFFF","OEO","OEEEOOEOOEOOOOOEEO"⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem certified : ∀ p ∈ plans, p.Valid := by decide +kernel

def alternatives (i : ℕ) :=
  ((plans.filter (fun p => i%p.binary == p.residue%p.binary)).map
    (fun p => (p.ternary,p.residue%p.ternary))).dedup

def flagged (r : List (ℕ × ℕ)) (j : ℕ) : Bool :=
  r.any fun c => j%c.1 == c.2

def claimed (x : Label) := flagged (alternatives x.1) x.2

theorem smaller {n : ℕ} (yes : claimed (key n)=true) :
    ∃ p<n, p%12=5 ∧ Meet n p := by
  obtain ⟨c,mem,h⟩ := List.any_eq_true.mp yes
  obtain ⟨p,hit,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp mem)
  obtain ⟨valid,hb⟩ := List.mem_filter.mp hit
  exact Plan.selects (certified _ valid) (eq_of_beq hb) (eq_of_beq h)

def picked (x : Label) := x.1=2037 ∨ claimed x=true

instance (x : Label) : Decidable (picked x) := by unfold picked;infer_instance

theorem resolve {n : ℕ} (mark : n%12=5) (yes : picked (key n)) :
    ∃ p<n, p%12=5 ∧ Meet n p := by
  rcases yes with row|other
  · change n%2048=2037 at row
    exact all53 (by omega)
  exact smaller other

end CollatzMarks.Neighbor
