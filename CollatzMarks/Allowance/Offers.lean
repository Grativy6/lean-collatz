import CollatzMarks.Allowance.Leaves

/-! Verify the two surviving progressions in the forward direction.
At each proposed first meeting, check the preceding ordinary tick. -/
namespace CollatzMarks.Allowance
open Route Entrance Reverse
variable {q h : ℕ}

def row53 : Line := ⟨2176782336,475624445⟩
def row150 : Line := ⟨2176782336,1344545789⟩
def atTwo : Line := ⟨3265173504,713436668⟩
def atEighteen : Line := ⟨13947137604,8614809512⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem before :
    Side.priceTree row53 54 12 atTwo = true ∧ Side.priceTree row150 54 19 atEighteen = true :=
  by decide +kernel

theorem lines (q : ℕ) :
    Side.home (243*q+53) = row53.value q ∧ Side.home (243*q+150) = row150.value q := by
  unfold Side.home row53 row150 Line.value; dsimp; constructor <;> ring

theorem no_earlier (q : ℕ) :
    ¬Side.By (243*q+53) 11 2 ∧ ¬Side.By (243*q+150) 11 18 := by
  have a := path (s:=1) (x:=475624445) (a:=1) (y:=713436668) (by decide +kernel) (1088391168*q)
  have b := path (s:=10) (x:=1344545789) (a:=8) (y:=8614809512) (by decide +kernel) (2125764*q)
  rw [show 2^1*(1088391168*q)+475624445=row53.value q by unfold row53 Line.value; dsimp; ring,
    show 3^1*(1088391168*q)+713436668=atTwo.value q by unfold atTwo Line.value; dsimp; ring] at a
  rw [show 2^10*(2125764*q)+1344545789=row150.value q by unfold row150 Line.value; dsimp; ring,
    show 3^8*(2125764*q)+8614809512=atEighteen.value q by unfold atEighteen Line.value; dsimp; ring] at b
  constructor
  · rintro ⟨p,lt,mark,go⟩
    rw [(lines q).1] at lt go
    rw [at_last,a.1,a.2] at go
    exact Side.priceTree_ok before.1 lt mark go
  rintro ⟨p,lt,mark,go⟩
  rw [(lines q).2] at lt go
  rw [at_last,b.1,b.2] at go
  exact Side.priceTree_ok before.2 lt mark go

private theorem finish {n p v z i j a b : ℕ}
    (left : (collatzStep^[i]) n = v ∧ oddMoves n i = a)
    (right : (collatzStep^[j]) p = z ∧ oddMoves p j = b)
    (odd : z%2 ≠ 0) (matchAt : v=3*z+1) :
    (collatzStep^[j+1]) p = (collatzStep^[i]) n ∧
      oddMoves n i = a ∧ oddMoves p (j+1) = b+1 := by
  rw [Function.iterate_succ_apply',oddMoves,right.1,right.2,left.1,left.2,
    collatzStep,if_neg (by rw [Nat.even_iff]; exact odd),oddUpdate,if_neg odd,matchAt]
  exact ⟨rfl,rfl,rfl⟩

theorem first_three (q : ℕ) :
    let n := Side.home (243*q+53)
    let p := fast.value q
    p<n ∧ p%12=5 ∧ (collatzStep^[31]) p=(collatzStep^[3]) n ∧
      oddMoves n 3=1 ∧ oddMoves p 31=12 := by
  have a := path (s:=2) (x:=475624445) (a:=1) (y:=356718334) (by decide +kernel) (544195584*q)
  have b := path (s:=19) (x:=351917033) (a:=11) (y:=118906111) (by decide +kernel) (3072*q)
  rw [show 2^2*(544195584*q)+475624445=Side.home (243*q+53) by unfold Side.home; ring] at a
  rw [show 2^19*(3072*q)+351917033=fast.value q by unfold fast Line.value; dsimp; ring] at b
  exact ⟨by unfold Side.home fast Line.value; dsimp; omega,by unfold fast Line.value; dsimp; omega,
    finish a b (by omega) (by ring)⟩

theorem first_nineteen (q : ℕ) :
    let n := Side.home (243*q+150)
    let p := late.value q
    p<n ∧ p%12=5 ∧ (collatzStep^[47]) p=(collatzStep^[19]) n ∧
      oddMoves n 19=8 ∧ oddMoves p 47=19 := by
  have a := nineteen (243*q+150)
  have b := path (s:=28) (x:=994836521) (a:=18) (y:=1435801585) (by decide +kernel) (6*q)
  rw [show 2^28*(6*q)+994836521=late.value q by unfold late Line.value; dsimp; ring] at b
  exact ⟨by unfold Side.home late Line.value; dsimp; omega,by unfold late Line.value; dsimp; omega,
    finish a b (by omega) (by unfold cut19 Line.value; dsimp; ring)⟩

end CollatzMarks.Allowance
