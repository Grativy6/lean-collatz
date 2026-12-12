import CollatzMarks.Mirror.Decision
import CollatzMarks.Mirror.Margin

/-! Changing the ternary requirement changes the price. Keep the original
meeting at the r-th rise while requiring 3^d to divide the shifted start. -/
namespace CollatzMarks.Mirror
open Reverse
open private paid_seed from CollatzMarks.Mirror.Required
open private ratio from CollatzMarks.Mirror.Charge

private theorem room {r d s a t : ℕ} {marked : Bool}
    (cover : Covered r d) (q : Qualifies marked (r+d) s a t) : d<s := by
  obtain ⟨big,_,hit,cnt,rate⟩ := q
  by_contra! le
  have lo : 2^r*3^d ≤ 2^(t-(r+d))*4 :=
    (Nat.le_mul_of_pos_right _ (by omega : 0<a)).trans (paid_seed cover cnt hit)
  have charge : 2^s≤fee marked*2^s :=
    Nat.le_mul_of_pos_left _ (by cases marked <;> decide)
  apply rate.not_ge
  calc
    _ = 2^r*(3^s*2^d) := by rw [pow_add];ring
    _ ≤ 2^r*(2^s*3^d) := Nat.mul_le_mul_left _ (ratio le)
    _ = 2^s*(2^r*3^d) := by ring
    _ ≤ _ := Nat.mul_le_mul charge lo

/-- Cover is needed only in the necessary direction and to ensure
a positive length prefix remains after shifting the clock. -/
theorem retained_iff {marked : Bool} {r d k : ℕ} (pos : 0<r) (cover : Covered r d) :
    Retained marked r d k ↔ Possible marked (r+d) (k-r) := by
  constructor
  · intro input
    obtain ⟨large,ok⟩ := retained_required cover input
    exact (price_iff ..).mpr ⟨by omega,by omega,ok⟩
  intro ok
  obtain ⟨_,a,t,q⟩ := required ok
  have before := room cover q
  have enough : 0<k-r-d := by omega
  rw [show k-r=k-r-d+d by omega] at q
  obtain ⟨w,p,j,_,_,_,small,mark,_,long,first,ct⟩ :=
    realize_bits pos enough q 0 1 (by decide) (2^r-1) 0
      (by rw [Nat.sub_add_cancel (Nat.two_pow_pos r)])
  exact ⟨pos,w,p,j,small,mark,long,first,by omega⟩

/-- The least full cost at rise r+d, less d, is precisely the least
cost for r with d extra threes. In particular d=1 works at every
positive r, and all d work from r=192. -/
theorem transfer_price {marked : Bool} {r d l : ℕ} (pos : 0<r)
    (cover : Covered r d) (price : LeastPrice marked (r+d) l) (k : ℕ) :
    Retained marked r d k ↔ l≤k+d := by
  rw [retained_iff pos cover]
  constructor
  · intro ok
    have := price.2.2 _ ok
    have := (required ok).1
    omega
  · intro h
    exact price.2.1.mono (by omega)

/-- The quantitative margin persists with any number of retained
threes past a common rise threshold. -/
theorem joint_margin (m : ℕ) :
    ∃ R, ∀ r d, R≤r+d → 0<r → Covered r d → ¬Retained false r d (2*r+d+m) := by
  obtain ⟨R,above⟩ := unbounded_margin m
  refine ⟨R,?_⟩
  intro r d large pos cover ok
  obtain ⟨_,w,p,j,small,_,long,first,cheap⟩ := (retained_iff pos cover).mp ok
  have := above _ large w p j small long first
  omega

/-- Even a globally minimal price can be realized by a unit partner on
arbitrarily large originals in any positive orbit component while keeping
any compatible binary prefix. -/
theorem realize_retained {marked : Bool} {r d k : ℕ} (cover : Covered r d)
    (ok : Retained marked r d k) (B z : ℕ) (hz : 0<z)
    (ref bits : ℕ) (refRun : 2^r∣ref+1) :
    ∃ w p j, B<w ∧ Meet w z ∧ w ≡ ref [MOD 2^bits] ∧ p<w ∧ (marked=true → p%12=5) ∧ p%3≠0 ∧
      2^r*3^d∣w+1 ∧ fresh w p (2*r-1) j ∧ oddMoves p j=k := by
  obtain ⟨large,a,t,q⟩ := retained_required cover ok
  rw [show k-r=k-(r+d)+d by omega] at q
  have proof := realize_bits ok.1 (by omega : 0<k-(r+d)) q B z hz ref bits refRun
  rw [Nat.add_sub_of_le large.le] at proof
  exact proof

/-- Applied to an actual start, the two arithmetic equalities and the
phase are enough to rule out least unit failure. No size condition or
assumption on other orbits is needed for this use. -/
theorem excludes_least {marked : Bool} {r e s a t w u x d : ℕ} (hr : 0<r) (hs : 0<s)
    (ok : Qualifies marked (r+e) (s+e) a t)
    (start : w+1=2^r*3^e*u) (tailEq : x+a=2^(t-(r+e))*(4*u))
    (choice : x+1=3^(if marked then s-1 else s)*d)
    (phase : (2^(if marked then s-1 else s)*d)%9=5) :
    ¬LeastUnitFailure w := by
  obtain ⟨p,j,small,_,unit,meet,_,_⟩ := fixed hr hs ok start tailEq choice phase
  exact fun bad => bad.no_meeting small unit ⟨_,j,meet⟩

end CollatzMarks.Mirror
