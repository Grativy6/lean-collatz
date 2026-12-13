import CollatzMarks.Neighbor.Switch
import CollatzMarks.VisitRay.Ordinary

/-! Both comparisons have specified clocks. Exactly one equality
holds at those clocks. Another choice could still meet later. -/
namespace CollatzMarks.Neighbor
open ExitBudget Reverse
variable {x r u : ℕ}

def shortHit (x r : ℕ) :=
  (collatzStep^[2*r+1]) x = (collatzStep^[2*r]) (x/2)
def longHit (x r : ℕ) :=
  (collatzStep^[2*r+2]) x = (collatzStep^[2*r+3]) (2*x+1)

theorem odd_exit (odd : u%2=1) (r : ℕ) : 3^r*u%2=1 :=
  Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=r)).mul (Nat.odd_iff.mpr odd))

theorem short_phase (run : x+1=2^r*u) (pos : 0<r) (odd : u%2=1) :
    (shortHit x r ↔ 3^r*u%4=1) ∧
    (shortHit x r → oddMoves x (2*r+1)=oddMoves (x/2) (2*r)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have tail : x/2+1=2^j*u := by rw [pow_succ',Nat.mul_assoc] at run;omega
  obtain ⟨h,a⟩ := after run odd
  obtain ⟨l,b⟩ := after tail odd
  have big := end_eq run
  have small := end_eq tail
  have par := odd_exit odd j
  rw [pow_succ',Nat.mul_assoc] at big ⊢
  unfold shortHit
  rw [h,show 2*(j+1)=2*j+1+1 by omega,Function.iterate_succ_apply' collatzStep (2*j+1),
    l,collatzStep]
  simp only [Nat.even_iff]
  constructor
  · split <;> omega
  intro hit
  have go : (collatzStep^[2*j+1]) (x/2)%2≠0 := by split at hit <;> omega
  rw [show 2*(j+1)=2*j+1+1 by omega] at a
  rw [a,(VisitRay.triple go).2.1,b]

theorem long_phase (run : x+1=2^r*u) (odd : u%2=1) :
    (longHit x r ↔ 3^r*u%4=3) ∧
    (longHit x r → oddMoves x (2*r+2)=oddMoves (2*x+1) (2*r+3)) := by
  have more : 2*x+1+1=2^(r+1)*u := by rw [pow_succ',Nat.mul_assoc,←run];omega
  obtain ⟨h,a⟩ := after run odd
  obtain ⟨l,b⟩ := after more odd
  have big := end_eq more
  have small := end_eq run
  have par := odd_exit odd r
  rw [pow_succ',Nat.mul_assoc] at big
  have align : 2*r+3=2*(r+1)+1 := by omega
  unfold longHit
  rw [align,show 2*r+2=2*r+1+1 by rfl,Function.iterate_succ_apply' collatzStep (2*r+1),
    h,l,collatzStep]
  simp only [Nat.even_iff]
  constructor
  · split <;> omega
  intro hit
  have go : (collatzStep^[2*r+1]) x%2≠0 := by split at hit <;> omega
  rw [oddMoves,oddUpdate,if_neg go,a,b]

end CollatzMarks.Neighbor
