import CollatzMarks.AfterTurn.Price

/-! An odd run that exits through two even inputs has a smaller
partner. The first such exit in a hypothetical failing component
cannot begin below twice the least failing start. -/
namespace CollatzMarks.AfterTurn
open IntervalMap ExitBudget

def DoubleExit (x : ℕ) : Prop :=
  ∃ r>0, 2^r∣x+1 ∧ endValue x r%4=0

variable {x k p r : ℕ}

theorem adjacent (run : 2^(r+1)∣2*p+1+1) :
    endValue (2*p+1) (r+1)=3*endValue p r+2 := by
  obtain ⟨u,start⟩ := run
  rw [pow_succ',Nat.mul_assoc] at start
  have left : p+1=2^r*u := by omega
  have right : 2*p+1+1=2^(r+1)*u := by rw [pow_succ',Nat.mul_assoc,←left];omega
  have eq := end_eq right
  rw [pow_succ',Nat.mul_assoc,←end_eq left] at eq
  omega

/-- The two inputs leading to this state are 2p and 2p+1. From p
itself one halving is already paid. -/
theorem DoubleExit.parent (ok : DoubleExit x) : Meet x (x/2) := by
  obtain ⟨r,pos,run,side⟩ := ok
  have odd : 2∣x+1 := (dvd_pow_self 2 pos.ne').trans run
  obtain ⟨p,rfl⟩ : ∃ p, x=2*p+1 := ⟨x/2,by omega⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have ratio := adjacent run
  change endValue (2*p+1) (r+1)%4=0 at side
  refine ⟨2*(r+1)+1,2*r+2,?_⟩
  rw [show (2*p+1)/2=p by omega,Function.iterate_succ_apply',
    Function.iterate_succ_apply' collatzStep (2*r+1),Function.iterate_succ_apply' collatzStep (2*r)]
  change collatzStep (endValue (2*p+1) (r+1))=collatzStep (collatzStep (endValue p r))
  simp only [collatzStep,Nat.even_iff]
  split_ifs <;> omega

theorem close_bound (bad : Minimum k) (pos : 0<x) (meet : Meet k x) (exit : DoubleExit x) :
    2*k+1≤x := by
  have big := bad.large
  have bound := bad.floor pos meet
  have less := bad.floor (by omega : 0<x/2) (meet.trans exit.parent)
  obtain ⟨r,rp,run,_⟩ := exit
  have odd : 2∣x+1 := (dvd_pow_self 2 rp.ne').trans run
  omega

/-- The bound is attained at the second member of the very first
adjacent failure. It is the least *failing* double exit anywhere. -/
theorem first_double (bad : Minimum k) :
    DoubleExit (2*k+1) ∧ ¬ReachesOne (2*k+1) ∧
      ∀ x, 0<x → DoubleExit x → ¬ReachesOne x → 2*k+1≤x := by
  obtain ⟨r,u,_,start,_,turn⟩ := bad.turn
  have run : 2^(r+1)∣2*k+1+1 := ⟨u,by rw [pow_succ',Nat.mul_assoc,←start];omega⟩
  refine ⟨⟨r+1,by omega,run,by rw [adjacent run];omega⟩,
    fun yes => bad.first.bad (.inr yes),?_⟩
  intro x pos exit fails
  have small : k≤x := le_of_not_gt fun lt => fails (bad.earlier _ pos lt)
  have big := bad.large
  have left : k≤x/2 := le_of_not_gt fun lt =>
    fails (exit.parent.reachesOne_iff.mpr (bad.earlier _ (by omega) lt))
  obtain ⟨i,hi,run,_⟩ := exit
  have odd : 2∣x+1 := (dvd_pow_self 2 hi.ne').trans run
  omega

end CollatzMarks.AfterTurn
