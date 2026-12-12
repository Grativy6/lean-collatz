import CollatzMarks.Rewind

/-! Any occurrence of v and 3v+2 with v congruent to 2 modulo 3
gives an opportunity to shorten a discrepancy. Positions on the
two paths may be chosen independently. -/
namespace CollatzMarks.Crossing
open Roll
open private before after failed from CollatzMarks.Roll.Directed

def Connection (x y : ℕ) : Prop :=
  ∃ i j : ℕ, let v := (collatzStep^[i]) x
    v%3=2 ∧ (collatzStep^[j]) y=3*v+2

def Separate (q : ℕ) := ¬Connection (left q) (right q) ∧ ¬Connection (right q) (left q)

/-- On hitting the offset, either there is a meeting or both
clocks advance positively into another pair. -/
private theorem split {v : ℕ} (rem : v%3=2) :
    Meet v (3*v+2) ∨
    ∃ i j w : ℕ, 0 < i ∧ 0 < j ∧
      (collatzStep^[i]) v=right w ∧ (collatzStep^[j]) (3*v+2)=left w := by
  obtain ⟨r,u,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd (show v+1≠0 by omega)
  let z := 3^r*u-1
  have pos := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=r))
    (by have := Nat.odd_iff.mp odd;omega : 0<u)
  have eq : z+1=3^r*u := Nat.sub_add_cancel pos
  have vz : (collatzStep^[2*r]) v=z := by
    apply Rewind.through_odds
    rw [eq,fac];ring
  have yz : (collatzStep^[2*r]) (3*v+2)=3*z+2 := by
    apply Rewind.through_odds
    rw [show 3*z+2+1=3*(z+1) by omega,show 3*v+2+1=3*(v+1) by omega,eq,fac];ring
  have even : z%2=0 := by
    have := Nat.odd_iff.mp ((show Odd ((3:ℕ)^r) from (by decide : Odd (3:ℕ)).pow).mul odd)
    omega
  have res : z%3=2 := by
    cases r with
    | zero => norm_num at eq fac;omega
    | succ r => rw [pow_succ',mul_assoc] at eq;omega
  have first : (collatzStep^[2+2*r]) v=collatzStep (z/2) := by
    rw [Function.iterate_add_apply,vz]
    change collatzStep (collatzStep z)=_
    rw [show collatzStep z=z/2 by simp [collatzStep,Nat.even_iff,even]]
  have second : (collatzStep^[1+2*r]) (3*v+2)=(3*z+2)/2 := by
    rw [Function.iterate_add_apply,yz,Function.iterate_one,collatzStep,
      if_pos (by rw [Nat.even_iff];omega)]
  by_cases ok : z%4=2
  · refine Or.inl ⟨_,_,first.trans (Eq.trans ?_ second.symm)⟩
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
    omega
  · refine Or.inr ⟨2+2*r,1+2*r,z/12,by omega,by omega,?_,?_⟩
    · rw [first,collatzStep,if_pos (by rw [Nat.even_iff];omega),right]
      omega
    · rw [second,left]
      omega

theorem progress {x y : ℕ} (h : Connection x y) :
    Meet x y ∨ ∃ i j w : ℕ, 0 < i ∧ 0 < j ∧
      (collatzStep^[i]) x=right w ∧ (collatzStep^[j]) y=left w := by
  obtain ⟨a,b,rem,eq⟩ := h
  rcases split rem with ⟨i,j,joined⟩|⟨i,j,w,hi,hj,l,r⟩
  · exact .inl ⟨i+a,j+b,by rw [Function.iterate_add_apply,Function.iterate_add_apply,eq];exact joined⟩
  · refine .inr ⟨i+a,j+b,w,by omega,by omega,?_,?_⟩
    · rw [Function.iterate_add_apply];exact l
    · rw [Function.iterate_add_apply,eq];exact r

def Diff (x y t : ℕ) :=
  ((collatzStep^[t]) x=1 ∧ ¬ReachesOne y) ∨ ((collatzStep^[t]) y=1 ∧ ¬ReachesOne x)

theorem Diff.symm {x y t : ℕ} (h : Diff x y t) : Diff y x t := Or.symm h

theorem shortens {x y t : ℕ} (h : Diff x y t) (e : Connection x y) :
    ∃ u<t, ∃ w, Diff (left w) (right w) u := by
  rcases progress e with meet|⟨i,j,w,pi,pj,a,b⟩
  · rcases h with ⟨hit,no⟩|⟨hit,no⟩
    · exact (no (meet.reachesOne_iff.mp ⟨t,hit⟩)).elim
    · exact (no (meet.reachesOne_iff.mpr ⟨t,hit⟩)).elim
  have nz : w≠0 := by
    intro zero
    subst w
    rcases h with ⟨_,no⟩|⟨_,no⟩
    · exact failed no b ⟨9,by decide +kernel⟩
    · exact failed no a ⟨1,by decide⟩
  rcases h with ⟨hit,no⟩|⟨hit,no⟩
  · have high := before hit a (by unfold right;omega)
    exact ⟨t-i,by omega,w,.inr ⟨after hit a high,failed no b⟩⟩
  · have high := before hit b (by unfold left;omega)
    exact ⟨t-j,by omega,w,.inl ⟨after hit b high,failed no a⟩⟩

/-- Any failure supplies a specific parameter at which the two
trajectories never make a connection, in either order. -/
theorem obstruction (bad : ¬CollatzTarget) :
    ∃ q t, Separate q ∧ Diff (left q) (right q) t := by
  classical
  have ex : ∃ t, ∃ q, Diff (left q) (right q) t := by
    rw [RunPair.collatz_iff_transfer] at bad
    push Not at bad
    obtain ⟨q,⟨t,hit⟩,fail⟩ := bad
    exact ⟨t,q,.inr ⟨hit,fail⟩⟩
  obtain ⟨q,h⟩ := Nat.find_spec ex
  refine ⟨q,_,⟨?_,?_⟩,h⟩
  · intro e
    obtain ⟨i,lt,rest⟩ := shortens h e
    exact Nat.find_min ex lt rest
  · intro e
    obtain ⟨i,lt,rest⟩ := shortens h.symm e
    exact Nat.find_min ex lt rest

theorem reduced : CollatzTarget ↔
    ∀ q, Separate q → (ReachesOne (left q) ↔ ReachesOne (right q)) := by
  constructor
  · intro all q _
    exact iff_of_true (all _ (by unfold left;omega)) (all _ (by unfold right;omega))
  · intro check
    by_contra bad
    obtain ⟨q,t,sep,⟨hit,no⟩|⟨hit,no⟩⟩ := obstruction bad
    · exact no ((check q sep).mp ⟨t,hit⟩)
    · exact no ((check q sep).mpr ⟨t,hit⟩)

end CollatzMarks.Crossing
