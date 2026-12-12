import CollatzMarks.Mirror.First
import CollatzMarks.ShortReturn.Control

/-! At the end of this high run the two-group result is independent
of the last odd quotient, though the one-group result depends on it. -/
namespace CollatzMarks.Mirror
open Cluster Cluster.Repeated
open private peel_pow from CollatzMarks.Origin

theorem two_prices {w : ℕ} (lane : w%9=2) (odd : w%2=1) :
    gate (jump w)=w ∧
    ((index w%2=0 ∧ 2*(best (jump w)+1)=w+1) ∨
     (index w%2=1 ∧ 3*(best (jump w)+1)=2*(w+1))) := by
  refine ⟨high_eq rfl lane,?_⟩
  have cap : 2 ≤ index w := ShortReturn.index_bound (by omega : 2^1∣w+1)
  have slot := middle_slot (rfl : jump w=jump w) lane
  have hi : 2≤rank (jump w) := by omega
  have rel : 3*(least (jump w)+1)=2*(second (jump w)+1) := by
    rw [formula,second_formula hi,show rank (jump w)-1=rank (jump w)-2+1 by omega,pow_succ]
    ring
  rcases slot with t|t
  · have eq : second (jump w)=w := by rw [second,←t,back]
    rw [eq] at rel
    right
    rw [best,if_pos (by omega : least (jump w)%3≠0)]
    exact ⟨by omega,rel⟩
  · have eq : partner (jump w)=w := by rw [partner,←t,back]
    rw [partner_eq hi] at eq
    left
    rw [best,if_neg (by omega : ¬least (jump w)%3≠0),if_neg (by omega : rank (jump w)≠1)]
    omega

theorem high_price (v : ℕ) :
    best (26244*v+20351)=6912*v+5359 := by
  let w := 26244*v+20351
  have cut : 4*w+1=3^5*(432*v+335) := by unfold w;ring
  have peel := peel_pow (by omega : (432*v+335)%3≠0) 5
  have l := formula w
  rw [rank,core,cut,peel] at l
  norm_num at l
  change best w=_
  rw [best,if_pos (by omega : least w%3≠0)]
  omega

theorem plateau (v : ℕ) :
    let n := 4096*v+3175
    let w := 26244*v+20351
    pick (jump w)=6912*v+5359 ∧
    (∀ x, near x (jump w) → x%3≠0 → n<x) ∧ n<jump w := by
  intro n w
  obtain ⟨g,law⟩ := two_prices (by unfold w;omega : w%9=2) (by unfold w;omega)
  have e : pick (jump w)=6912*v+5359 := by
    rw [pick,g,show best w=6912*v+5359 from high_price v]
    apply min_eq_right
    unfold w at *
    omega
  have prev : ∀ x, near x (jump w) → x%3≠0 → n<x := by
    intro x h u
    have lo := (minimum (forward (by unfold w;omega : w%3≠0))).2.2 x h u
    rw [e] at lo
    unfold n;omega
  refine ⟨e,prev,?_⟩
  obtain ⟨r,u,o,b⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : w+1≠0)
  have exit := (decode b o).2
  have scale : 2^r*u≤3^(extra (3^r*u))*(3^r*u) :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) r)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  unfold n
  have eq : w=26244*v+20351 := rfl
  omega

end CollatzMarks.Mirror
