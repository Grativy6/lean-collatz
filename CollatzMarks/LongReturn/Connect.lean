import CollatzMarks.LongReturn.Size
import CollatzMarks.LongReturn.First

/-! The odd path and the even path meet. Large size makes the meeting
fresh without a global assumption about cycles. -/
namespace CollatzMarks.LongReturn
open Reverse Mirror

def atRise (v r : ℕ) := (collatzStep^[2*r]) (raised v)

theorem observation {v r : ℕ} (pos : 0<r) (long : 2^r∣raised v+1) :
    let y := atRise v r
    y%3=2 ∧ start v≤y ∧ 2^r*(y+1)=3^r*(raised v+1) ∧
    (collatzStep^[17+2*r]) (start v)=2*y ∧
    (collatzStep^[16+2*r]) (start v)%2=1 := by
  have bal := row long
  have hi : start v≤atRise v r := by
    have le := Nat.mul_le_mul_right (raised v+1) (Nat.pow_le_pow_left (by decide : 2≤3) r)
    rw [←bal] at le
    have ge := Nat.le_of_mul_le_mul_left le (Nat.two_pow_pos _)
    have := (by unfold start raised;omega : start v≤raised v)
    unfold atRise;omega
  obtain _|h := r
  · omega
  obtain ⟨odd,_,even,unit⟩ := branch long
  refine ⟨unit,hi,bal,?_,?_⟩
  · rw [show 17+2*(h+1)=2*h+1+18 by omega,Function.iterate_add_apply,(at_eighteen v).1]
    exact even
  rw [show 16+2*(h+1)=2*h+18 by omega,Function.iterate_add_apply,(at_eighteen v).1]
  exact odd

theorem scaled {r R y w : ℕ} (le : r≤R) (h : 2^r*(y+1)=3^r*(w+1)) :
    2^R*(y+1)≤3^R*(w+1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,pow_add 3,Nat.mul_right_comm,Nat.mul_right_comm (3^r),h]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

/-- The requested rise r and the price parameter R can differ.
Extra ternary digits are paid for by increasing R. -/
structure Return (v r R p j : ℕ) : Prop where
  less : p<start v
  mark : p%12=5
  price : oddMoves p j=18*R/5+54
  time : j≤10*R+133
  fresh : Mirror.fresh (start v) p (17+2*r) j

theorem connect {v r R p z a : ℕ} (pos : 0<r) (extra : r≤R) (long : 2^r∣raised v+1)
    (big : 4^(10*R+133)≤start v)
    (line : Route (4*atRise v r) z (R+16) a) (paid : 2*a≤5*(R+16)+3)
    (marked : p%12=5) (go : (collatzStep^[3+2*prefixLen R]) p=z)
    (cost : oddMoves p (3+2*prefixLen R)=1+prefixLen R)
    (left : 3^(prefixLen R+1)*(p+1)<4*2^(prefixLen R)*(z+1)) :
    Return v r R p (3+2*prefixLen R+(R+16+a)+1) := by
  obtain ⟨_,le,bal,hit,odd⟩ := observation pos long
  obtain ⟨_,price,cap⟩ := budgets (pos.trans_le extra) paid
  have smaller := cheaper (pos.trans_le extra) paid (scaled extra bal) (reduced_size line left)
  let t := 3+2*prefixLen R+(R+16+a)
  have right : (collatzStep^[t]) p=4*atRise v r := by
    rw [show t=R+16+a+(3+2*prefixLen R) by unfold t;omega,Function.iterate_add_apply,go]
    exact line.direct.1
  have last : (collatzStep^[t+1]) p=2*atRise v r := by
    rw [Function.iterate_succ_apply',right,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
    omega
  refine ⟨smaller,marked,?_,by omega,?_⟩
  · rw [oddMoves,oddMoves_add,go,cost,line.direct.2]
    have zero : oddUpdate ((collatzStep^[t]) p)=0 := by rw [right,oddUpdate,if_pos (by omega)]
    change 1+prefixLen R+(R+16)+oddUpdate ((collatzStep^[t]) p)=_
    omega
  rw [show 17+2*r=16+2*r+1 by omega] at hit ⊢
  apply first (B:=10*R+133) hit last _ (by omega) (by unfold t;omega) (by omega)
  rw [right];omega

end CollatzMarks.LongReturn
