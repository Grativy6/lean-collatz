import CollatzMarks.PairMap.Origin
import CollatzMarks.Progression

/-! Every address on the 48-move line admits a uniform meeting
with the ordinary partner. No finite clock cap suffices near index zero. -/
namespace CollatzMarks.PairMap

/-- A meeting within a square of ordinary clocks, at one supplied pair. -/
def Box (x y h : ℕ) := ∃ i≤h, ∃ j≤h, (collatzStep^[i]) x=(collatzStep^[j]) y

def Stable (q : ℕ) := Balanced (4*scale) (3*scale) (lhs q) (rhs q)

theorem address (r : ℕ) {m : ℕ} (step : 0<m) :
    ∃ a h i j : ℕ, ∀ t : ℕ, (collatzStep^[i]) (lhs (r+m*(a+2^h*t))) =
      (collatzStep^[j]) (rhs (r+m*(a+2^h*t))) := by
  have ok : Compatible (4*scale) (3*scale) := ⟨0,1,2,0,by ring⟩
  obtain ⟨a,h,i,j,hit⟩ := ok.inside (by decide) 22581399132720201727 16936049349540151295 r step
  exact ⟨a,h,i,j,fun t => by rw [left,right,Nat.add_comm, Nat.add_comm 16936049349540151295,hit]⟩

/-- Even if the desired component is specified independently, a
uniform meeting is available beyond any floor in any 2,3-address. -/
theorem choose {z : ℕ} (pos : 0<z) (r b d floor : ℕ) :
    ∃ q>floor, Stable (r+2^b*3^d*q) ∧ Meet (lhs (r+2^b*3^d*q)) z := by
  let m := 2^b*3^d
  have pm : 0<m := by unfold m;positivity
  obtain ⟨a,h,i,j,hit⟩ := address r pm
  obtain ⟨t,large,_,yes⟩ := Progression.meets_every_address pos (17+b+h) (31+d)
    (lhs (r+m*a)) (floor+1)
  let q := a+2^h*t
  let k := r+m*q
  have far : floor<q := by
    have := Nat.le_mul_of_pos_left t (Nat.two_pow_pos h)
    unfold q;omega
  refine ⟨q,far,?_,?_⟩
  · change Balanced (4*scale) (3*scale) (lhs k) (rhs k)
    refine of_progression (i:=i) (j:=j) (Nat.mul_pos pm (Nat.two_pow_pos h)) ?_
    intro u
    have eq := hit (t+u)
    rw [left,right] at eq ⊢
    unfold k q
    convert eq using 2 <;> ring
  change Meet (lhs k) z
  have eq : lhs k=lhs (r+m*a)+2^(17+b+h)*3^(31+d)*t := by
    rw [left,left]
    unfold k q m scale
    rw [pow_add,pow_add 2 17,pow_add 3 31];ring
  rw [eq]
  exact yes

theorem large_miss {h t : ℕ} (large : 4^h*(lhs 0+rhs 0)<t) :
    ¬Box (lhs (2^(h+1)*t)) (rhs (2^(h+1)*t)) h := by
  have bad : ¬Balanced (4*scale) (3*scale) (lhs 0) (rhs 0) :=
    fun ok => no_bound ok.fixed.bounded
  rintro ⟨i,li,j,lj,hit⟩
  apply avoid bad large li lj
  simpa only [left,right,Nat.mul_zero,Nat.add_zero,Nat.mul_assoc] using hit

/-- An arbitrarily late but stable pair, in any chosen component,
agreeing at every requested low bit and trit with the convergent origin. -/
theorem late {z : ℕ} (pos : 0<z) (b d h floor : ℕ) :
    ∃ k>floor, 2^b*3^d∣k ∧ Stable k ∧ ¬Box (lhs k) (rhs k) h ∧ Meet (lhs k) z := by
  obtain ⟨q,big,ok,yes⟩ := choose pos 0 (h+1+b) d (floor+4^h*(lhs 0+rhs 0))
  let t := 2^b*3^d*q
  have tq : q≤t := Nat.le_mul_of_pos_left _ (by positivity)
  have far := Nat.le_mul_of_pos_left t (Nat.two_pow_pos (h+1))
  have eq : 0+2^(h+1+b)*3^d*q=2^(h+1)*t := by unfold t;rw [pow_add];ring
  rw [eq] at ok yes
  exact ⟨_,by omega,⟨2^(h+1)*q,by unfold t;ring⟩,ok,large_miss (by omega),yes⟩

theorem late_target (b d h floor : ℕ) : CollatzTarget ↔
    ∀ k>floor, 2^b*3^d∣k → Stable k → ¬Box (lhs k) (rhs k) h → ReachesOne (lhs k) := by
  constructor
  · intro all k _ _ _ _
    exact all _ (by rw [left];omega)
  intro test z pos
  obtain ⟨k,big,res,ok,bad,meet⟩ := late pos b d h floor
  exact meet.reachesOne_iff.mp (test k big res ok bad)

end CollatzMarks.PairMap
