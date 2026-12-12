import CollatzMarks.Cluster.Clocks
import CollatzMarks.Progression

/-! An arbitrarily long delay in observing a meeting, even on two
convergent trajectories that already merge on the first ordinary step. -/
namespace CollatzMarks.Cluster

/-- Exact cost for two paths entering the same state immediately.
For an odd input y, the other input is 2*(3*y+1). -/
theorem delayed {y : ℕ} (odd : y%2=1) :
    let x := 2*(3*y+1)
    x≠y ∧ collatzStep x=collatzStep y ∧
    jump (jump x)=jump y ∧
    Observed x (index y+2) ∧ Observed y (index y+2) ∧
    ∀ t, 0<t → t < index y+2 → ¬Observed y t := by
  intro x
  have s : collatzStep y=3*y+1 := by
    rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  have a : collatzStep x=collatzStep y := by unfold x;rw [s];simp [collatzStep]
  have i : index x=0 := by rw [show x=2*(3*y+1) by rfl,(even_start _).1];omega
  have j : jump x=(collatzStep^[2]) y := by
    rw [←clock,i]
    change collatzStep (collatzStep x)=collatzStep (collatzStep y)
    rw [a]
  obtain ⟨m,n⟩ := odd_start odd
  have e : index y=index (jump x)+2 := by rw [j];exact n
  refine ⟨by unfold x;omega,a,by rw [j,m],?_,?_,?_⟩
  · have obs := advance (x:=x) (advance (zero_time _))
    rwa [show index x+2+(index (jump x)+2+0)=index y+2 by omega] at obs
  · simpa only [Nat.add_zero] using advance (x:=y) (zero_time _)
  · intro t pos lt h
    obtain ⟨s,_,eq⟩ := positive_time h pos
    omega

/-- No fixed delay after the first merge is safe, even if we only
ask about paths known to reach one. Both starts can exceed the
same preassigned lower bound. -/
theorem unbounded (B : ℕ) :
    ∃ x>B, ∃ y>B, x≠y ∧ collatzStep x=collatzStep y ∧ ReachesOne x ∧ ReachesOne y ∧
      ∃ d>B+1, Observed x d ∧ Observed y d ∧
        (collatzStep^[d]) x=(collatzStep^[d]) y ∧
        ∀ t, 0<t → t<d → ¬(Observed x t ∧ Observed y t) := by
  obtain ⟨q,large,done⟩ :=
    Progression.convergent_in_every_address (B+2) 0 (2^(B+1)-1) (B+1)
  let y := 2^(B+1)-1 + (2^(B+2)*3^0)*q
  have gy : ReachesOne y := done
  have big := Nat.le_mul_of_pos_left q (Nat.mul_pos (Nat.two_pow_pos (B+2)) (by decide : 0<3^0))
  have hi : B<y := by unfold y;omega
  have fac : y+1=2^(B+1)*(2*q+1) := by
    unfold y
    rw [pow_succ 2 (B+1),pow_zero,mul_one,Nat.add_right_comm,
      Nat.sub_add_cancel (Nat.two_pow_pos _)]
    ring
  have odd : y%2=1 := by rw [pow_succ',Nat.mul_assoc] at fac;omega
  have e := (decode fac (Nat.odd_iff.mpr (by omega))).1
  obtain ⟨ne,a,b,s,t,earlier⟩ := delayed odd
  let x := 2*(3*y+1)
  have m : Meet x y := ⟨1,1,a⟩
  refine ⟨x,by unfold x;omega,y,hi,ne,a,m.reachesOne_iff.mpr gy,gy,
    index y+2,by omega,s,t,?_,fun d pos lt both => earlier d pos lt both.2⟩
  rw [show index y+2=(index y+1)+1 by omega,
    Function.iterate_succ_apply collatzStep (index y+1) x,
    Function.iterate_succ_apply collatzStep (index y+1) y]
  exact congrArg _ a

end CollatzMarks.Cluster
