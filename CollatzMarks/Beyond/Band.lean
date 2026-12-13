import CollatzMarks.Spare.Trit

/-! Keep the original cutoff n when the observed path moves to k.
The band records more than a failure to reach k. At every binary
scale it also excludes nearby odd targets. Width is b/m. -/
namespace CollatzMarks.Beyond
open Entrance Reverse Halving ExitBudget
variable {n k p j d h y m b u v : ℕ}

structure Band (n k d m b : ℕ) : Prop where
  unit : 0<m
  high : n≤k
  block : ∀ h y, 2^h*k≤y → m*(y+1)≤2^h*(m*(k+1)+b) →
    y%2=1 ∨ y=k → ¬Sender n y d

theorem Band.here (ok : Band n k d m b) : ¬Sender n k d :=
  ok.block 0 k (by simp) (by simp) (.inr rfl)

theorem Band.narrow (ok : Band n k d m b) (le : u≤b) : Band n k d m u :=
  ⟨ok.unit,ok.high,fun h y low top =>
    ok.block h y low (top.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left le _)))⟩

theorem initial (odd : n%2=1) (tag : n%3^d≤1) (unit : 0<m) : Band n n d m m := by
  have no : ¬Sender n n d := by
    rintro ⟨p,_,lt,j,hit,bill⟩
    have run : 2^1∣n+1 := by norm_num;omega
    have reach : (collatzStep^[j+2*1]) p=endValue n 1 := by
      rw [Nat.add_comm,Function.iterate_add_apply,hit];rfl
    have fee : oddMoves p (j+2*1)≤1+d := by rw [oddMoves_add,hit,rise_count run];omega
    exact lt.not_ge (PairArrival.at_top (by decide : 0<1) tag (A:=1) le_rfl
      (by omega) run reach fee)
  refine ⟨unit,le_rfl,?_⟩
  intro h y low top shape
  have upper : y+1≤2^h*(n+2) := by
    rw [←Nat.mul_succ, Nat.mul_left_comm (2^h)] at top
    exact Nat.le_of_mul_le_mul_left top unit
  rcases shape with yes|rfl
  · by_cases zero : h=0
    · rw [zero,pow_zero,one_mul] at low upper
      rwa [show y=n by omega]
    have two := dvd_pow_self 2 zero
    have big : 2≤2^h := Nat.le_of_dvd (Nat.two_pow_pos _) two
    have even := dvd_mul_of_dvd_left two n
    have lt : y-2^h*n<2*2^h := by
      rw [Nat.mul_add,Nat.mul_comm (2^h) 2] at upper;omega
    have sum : 2^h*n+(y-2^h*n)=y := by omega
    have stop := Spare.barrier (by rwa [sum]) big (by omega) lt tag
    rwa [sum] at stop
  exact no

/-- Remove any trailing halvings. A smaller positive source
cannot consist solely of halvings because the target is high. -/
theorem last_odd (high : n≤y) (low : p<n)
    (hit : (collatzStep^[j]) p=y) (bill : oddMoves p j≤d+1) :
    ∃ a x, x%2=1 ∧ 3*x+1=2^a*y ∧ AtCost p x d := by
  induction j generalizing y with
  | zero => rw [Function.iterate_zero_apply] at hit;omega
  | succ j ih =>
    let x := (collatzStep^[j]) p
    rw [Function.iterate_succ_apply',collatzStep] at hit
    rw [oddMoves,oddUpdate] at bill
    by_cases e : x%2=0
    · rw [if_pos (Nat.even_iff.mpr e)] at hit
      change x/2=y at hit
      obtain ⟨a,z,odd,eq,yes⟩ := ih (y:=2*y) (by omega)
        (by change x=_;omega) (by omega)
      exact ⟨a+1,z,odd,by rw [pow_succ,Nat.mul_assoc,eq],yes⟩
    rw [if_neg (mt Nat.even_iff.mp e)] at hit
    rw [if_neg e] at bill
    exact ⟨0,x,by omega,by rw [pow_zero,one_mul];exact hit,j,rfl,by omega⟩

end CollatzMarks.Beyond
