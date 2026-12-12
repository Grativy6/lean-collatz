import CollatzMarks.LongReturn.Coordinates

/-! Choose the initial residue for the prescribed meeting once.
The subsequent pairs then move on two explicit arithmetic progressions. -/
namespace CollatzMarks.LongReturn
open Mirror

def stride (e h : ℕ) := 2^e*3^(h+10)
def cost (r : ℕ) := 18*r/5+54
def duration (r a : ℕ) := 3+2*prefixLen r+(r+16+a)+1

private theorem affine_parent {p q z t h s j : ℕ}
    (a : 3^h*(3*p+5)=4*2^h*(z+2^s*t+1))
    (b : 3^h*(3*q+5)=4*2^h*(z+2^s*(t+3^(h+2)*j)+1)) :
    q=p+3*2^(h+s+2)*j := by
  have eq : 3^h*(3*q+5)=3^h*(3*(p+3*2^(h+s+2)*j)+5) := by
    calc
      _ = 4*2^h*(z+2^s*t+1)+4*2^h*2^s*3^(h+2)*j := by rw [b];ring
      _ = _ := by rw [←a,pow_add 3 h 2,pow_add 2 (h+s),pow_add 2 h s];ring
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^h) eq
  omega

private theorem build {v e r a z d : ℕ} (pos : 0<r) (le : r≤e)
    (big : 4^(10*(r+d)+133)≤start v) (len : 2^r∣raised v+1)
    (line : Route (4*atRise v r) z (r+d+16) a) (paid : 2*a≤5*(r+d+16)+3) :
    let h := prefixLen (r+d)
    let s := a+(e-r+4)
    ∃ t p, ∀ j, Return (advance v e (3^d*(t+3^(h+2)*j))) r (r+d)
      (p+3*2^(h+s+2)*j) (duration (r+d) a) := by
  intro h s
  obtain ⟨t,ph⟩ := prescribe z h s
  obtain ⟨d₀,eq,phase⟩ := ph 0
  rw [mul_zero,add_zero] at eq
  obtain ⟨p,_,_,_,_,base⟩ := attach eq phase
  refine ⟨t,p,fun j => ?_⟩
  obtain ⟨u,addr,good⟩ := ph j
  obtain ⟨q,mark,go,ct,size,formula⟩ := attach addr good
  rw [←affine_parent base formula]
  let k := t+3^(h+2)*j
  have step : 4*atRise (advance v e (3^d*k)) r =
      4*atRise v r+3^(r+d+16)*(2^(e-r+4)*k) := by
    rw [arrival len le,pow_add 3 (r+d),pow_add 3 r d,pow_add 3 r 16]
    ring
  have right := line.shifted (2^(e-r+4)*k)
  rw [←step,←Nat.mul_assoc (2^a),←pow_add] at right
  have large' : 4^(10*(r+d)+133)≤start (advance v e (3^d*k)) := by
    apply big.trans
    unfold start advance;omega
  exact connect pos (Nat.le_add_right ..) (shift_length len le _) large' right paid mark go ct size

/-- The cost of preserving d extra trits is bounded by the same price
function evaluated at r+d. The requested meeting stays at rise r. -/
theorem extend {v r : ℕ} (pos : 0<r) (long : 2^r∣raised v+1)
    (e d : ℕ) (le : r≤e) (big : 4^(10*(r+d)+133)≤start v) :
    ∃ t p a, 2*a≤5*(r+d+16)+3 ∧ ∀ j,
      Return (advance v e (3^d*(t+3^(prefixLen (r+d)+2)*j))) r (r+d)
        (p+3*2^(prefixLen (r+d)+(a+(e-r+4))+2)*j) (duration (r+d) a) := by
  have unit := (observation pos long).1
  obtain ⟨z,a,line,paid⟩ := route (x:=4*atRise v r) (by omega) (r+d+16)
  obtain ⟨t,p,along⟩ := build pos le big long line paid
  exact ⟨t,p,a,paid,along⟩

/-- For every requested rise r and chosen total run length e,
find an infinite line of original starts above any bound. Every
matching checkpoint is smaller, and the two clocks are constant. -/
theorem family (r e B : ℕ) (pos : 0<r) (le : r≤e) (two : 2≤e) :
    ∃ v p a, B<start v ∧ 2*a≤5*(r+16)+3 ∧
      ∀ j, let w := v+stride e (prefixLen r)*j
           w%6561=1830 ∧ Exact w e ∧
           Return w r r (p+3*2^(prefixLen r+(a+(e-r+4))+2)*j) (duration r a) := by
  obtain ⟨v,tern,exact',large'⟩ := large two (4^(10*r+133)+B+1)
  obtain ⟨t,p,a,paid,along⟩ := extend pos (exact'.divides le) e 0 le (by rw [Nat.add_zero r];omega)
  simp only [pow_zero,one_mul] at along
  refine ⟨advance v e t,p,a,?_,paid,?_⟩
  · have bound : start v≤start (advance v e t) := by unfold start advance;omega
    exact (Nat.succ_le_succ (Nat.le_add_left B (4^(10*r+133)))).trans (large'.trans bound)
  intro j
  dsimp only
  have move : advance v e t+stride e (prefixLen r)*j =
      advance v e (t+3^(prefixLen r+2)*j) := by
    unfold advance stride
    rw [pow_add 3 (prefixLen r) 10,pow_add 3 (prefixLen r) 2]
    ring
  rw [move]
  exact ⟨residue tern _ _,exact'.shift _,along j⟩

end CollatzMarks.LongReturn
