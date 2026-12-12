import CollatzMarks.Cluster.Unit
import CollatzMarks.WideGuard

/-! The three affine neighbours at any connection. One comparison
is always possible, without knowing the later Collatz tail. -/
namespace CollatzMarks.Bridge
open Cluster Roll RunPair Origin Wide
open private reachable from CollatzMarks.Thin

def up (x : ℕ) := 3*x+2

/-- Replacing a binary factor by a ternary factor leaves the grouped
destination unchanged, while changing the recorded ordinary time. -/
theorem same (x : ℕ) :
    jump (2*x+1)=jump (up x) ∧ index (2*x+1)=index (up x)+2 := by
  obtain ⟨e,u,o,f⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x+1≠0)
  have g : 2*x+1+1=2^(e+1)*u := by rw [pow_succ',Nat.mul_assoc,←f];omega
  have h : up x+1=2^e*(3*u) := by rw [Nat.mul_left_comm,←f,up];omega
  obtain ⟨a,b⟩ := Cluster.decode g o
  obtain ⟨c,d⟩ := Cluster.decode h ((by decide : Odd (3:ℕ)).mul o)
  rw [pow_succ,Nat.mul_assoc] at a b
  omega

/-- Exactly one neighbour shares the middle value's grouped destination.
The omitted neighbour might meet it later. -/
theorem adjacent {x e u : ℕ} (fac : x+1=2^e*u) (odd : Odd u) :
    (3^e*u%4=3 ∧ jump (up x)=jump x ∧ jump (up x)≠jump (up (up x))) ∨
    (3^e*u%4=1 ∧ jump (up x)≠jump x ∧ jump (up x)=jump (up (up x))) := by
  have f : up x+1=2^e*(3*u) := by rw [Nat.mul_left_comm,←fac,up];omega
  have g : up (up x)+1=2^e*(3*(3*u)) := by rw [Nat.mul_left_comm,←f,up];omega
  have o : Odd (3*u) := (by decide : Odd (3:ℕ)).mul odd
  have rem := Nat.odd_iff.mp ((show Odd ((3:ℕ)^e) from (by decide : Odd (3:ℕ)).pow).mul odd)
  have a := (Cluster.decode fac odd).2
  have b := (Cluster.decode f o).2
  have c := (Cluster.decode g ((by decide : Odd (3:ℕ)).mul o)).2
  rw [Nat.mul_left_comm (3^e)] at b c
  rw [Nat.mul_left_comm (3^e)] at c
  by_cases h : 3^e*u%4=1
  · have t : 3*(3^e*u)%4=3 := by omega
    have s : 3*(3*(3^e*u))%4=1 := by omega
    simp only [extra,h,t,s,if_false,if_true,show ¬3=1 by decide,pow_one,pow_zero,one_mul] at a b c
    omega
  · have t : 3*(3^e*u)%4=1 := by omega
    have s : 3*(3*(3^e*u))%4≠1 := by omega
    simp only [extra,if_neg h,if_neg s,if_pos t,pow_one,pow_zero,one_mul] at a b c
    omega

theorem either (x : ℕ) : Meet (up x) x ∨ Meet (up x) (up (up x)) := by
  obtain ⟨e,u,o,f⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x+1≠0)
  rcases adjacent f o with ⟨_,a,_⟩|⟨_,_,b⟩
  · exact .inl (Cluster.meet a)
  · exact .inr (Cluster.meet b)

/-- A smaller witness may reach the low neighbour at its own time.
The two observations of the other neighbours may also be asynchronous. -/
theorem via {q n r x y : ℕ} (src : Source q n r)
    (a : Meet (left q) (up x)) (b : Meet (right q) (up (up x)))
    (small : y<n) (unit : y%3≠0) (m : Meet y x) : Settled n := by
  obtain ⟨ph,_,_,l,k⟩ := Origin.replay (Origin.unique src)
  obtain ⟨j,hj⟩ := reachable n (r+3)
  have initial : Meet n (up x) := (show Meet n (left q) from ⟨j,0,hj.trans l⟩).trans a
  rcases either x with near|far
  · exact .inr ⟨_,small,unit,initial.trans (near.trans m.symm)⟩
  · obtain ⟨i,hi⟩ := reachable (partner n) (r+2)
    obtain ⟨lt,unit,_⟩ := partner_facts (by unfold phase at ph;omega : n%4=3)
    have step : Meet (partner n) (right q) := ⟨i,0,hi.trans k⟩
    exact .inr ⟨_,lt,by omega,(initial.trans far).trans (step.trans b).symm⟩

end CollatzMarks.Bridge
