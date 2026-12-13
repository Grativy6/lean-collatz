import CollatzMarks.Side.Address
import CollatzMarks.Side.Costs

/-! Two infinite families agree on the 25-bit parity window.
At eleven extra odd moves they first meet at 31. At twelve,
one family already meets a smaller checkpoint at step three. -/
namespace CollatzMarks.Side
open Entrance Reverse Thin Route
variable {i p h : ℕ}

def left (i : ℕ) := 203741+5971968*i
def right (i : ℕ) := 2874333+5971968*i
def quick (i : ℕ) := 900268869161+26388279066624*i

def originals : Line := ⟨53496602689536,1825102951421⟩
def atTwo : Line := ⟨80244904034304,2737654427132⟩
def atThirty : Line := ⟨18075490334784,616667771408⟩

theorem matching (i : ℕ) : home (left i)%2^25 = home (right i)%2^25 := by
  unfold home left right;omega

theorem far_branch (i : ℕ) : selected 3 6 (right i) :=
  every_lift (t:=2874333) (by unfold selected;decide +kernel) i

theorem near_branch (i : ℕ) : selected 3 0 (left i) := by
  have h := every_lift (t:=203741) (r:=3) (k:=0) (by unfold selected;decide +kernel) (729*i)
  rwa [show 203741+2^(3+(width 3+2))*3^0*(729*i)=left i by unfold width left;ring] at h

theorem data (i : ℕ) :
    home (left i)=originals.value i ∧ quick i<home (left i) ∧ quick i%12=5 ∧
    (collatzStep^[2]) (home (left i))=atTwo.value i ∧ oddMoves (home (left i)) 2=1 ∧
    (collatzStep^[30]) (home (left i))=atThirty.value i ∧ oddMoves (home (left i)) 30=11 := by
  have s := near_branch i
  have bal := (height (run s))
  rw [(top le_rfl s).1] at bal
  have firstSteps := path (s:=1) (x:=1825102951421) (a:=1) (y:=2737654427132)
    (by decide +kernel) (26748301344768*i)
  have n : home (left i)=2^1*(26748301344768*i)+1825102951421 := by
    unfold home left;ring
  rw [←n] at firstSteps
  obtain ⟨a,b⟩ := halved le_rfl s 4 16 (by decide)
  change (collatzStep^[30]) (home (left i))=_ at a
  refine ⟨by unfold home left originals Line.value;dsimp;ring,
    by unfold home quick left;omega,by unfold quick;omega,
    firstSteps.1.trans (by unfold atTwo Line.value;dsimp;ring),firstSteps.2,a.trans ?_,b⟩
  unfold turn at bal
  unfold left at bal ⊢
  unfold atThirty Line.value
  dsimp at bal ⊢;omega

theorem rapid (i : ℕ) :
    (collatzStep^[3]) (home (left i))=(collatzStep^[33]) (quick i) ∧
      oddMoves (home (left i)) 3=1 ∧ oddMoves (quick i) 33=13 := by
  have a := path (s:=2) (x:=1825102951421) (a:=1) (y:=1368827213566)
    (by decide +kernel) (13374150672384*i)
  have b := path (s:=20) (x:=900268869161) (a:=12) (y:=456275737855)
    (by decide +kernel) (25165824*i)
  rw [show 2^2*(13374150672384*i)+1825102951421=home (left i) by
    unfold home left;ring] at a
  rw [show 2^20*(25165824*i)+900268869161=quick i by unfold quick;ring] at b
  have odd : (3^12*(25165824*i)+456275737855)%2≠0 := by omega
  change (collatzStep^[32]) (quick i)=_ ∧ oddMoves (quick i) 32=12 at b
  refine ⟨a.1.trans ?_,a.2,?_⟩
  · rw [show 33=32+1 by decide,Function.iterate_succ_apply',b.1,collatzStep,
      if_neg (by rw [Nat.even_iff];exact odd)]
    ring
  rw [show 33=32+1 by decide,oddMoves,b.1,b.2,oddUpdate,if_neg odd]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem no_quick :
    priceTree originals 64 22 atThirty=true ∧ priceTree originals 64 13 atTwo=true :=
  by decide +kernel

end CollatzMarks.Side
