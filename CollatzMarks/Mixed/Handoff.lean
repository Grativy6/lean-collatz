import CollatzMarks.Mixed.Stitch

/-! A useful switch can lie just off the forward path. At 19455
modulo 2^18 the two-step offset is real, and can be cancelled when
we combine the clocks without knowing the subsequent run length. -/
namespace CollatzMarks.Stitch
open Mixed ExitBudget
open private profile_shift from CollatzMarks.Window
open private twice_time once_time from CollatzMarks.Mixed.Clocks

def source (q : ℕ) := 262144*q+19455
def pivot (q : ℕ) := 354294*q+26295
def other (q : ℕ) := 221184*q+16415
def middle (q : ℕ) := 531441*q+39443

theorem at_thirty (q : ℕ) :
    (collatzStep^[30]) (source q)=middle q ∧ Reverse.oddMoves (source q) 30=12 := by
  have eq : shortcutProfile 18 19455=(12,39443) := by decide +kernel
  have trace := ordinary_profile 18 q 19455
  rw [eq] at trace
  have paid := (Incoming.profile_bill 18 (source q)).1
  have count : Thin.odds 18 (source q)=12 := by
    unfold Thin.odds source
    rw [show (262144:ℕ)=2^18 by decide,profile_shift,eq]
  rw [count] at paid
  change (collatzStep^[30]) (262144*q+19455)=531441*q+39443 at trace
  exact ⟨trace,paid⟩

theorem from_pivot (q : ℕ) : Shows collatzStep (source q) (pivot q) (30,2) := by
  change (collatzStep^[30]) (source q)=collatzStep (collatzStep (pivot q))
  rw [(at_thirty q).1,collatzStep,collatzStep]
  unfold pivot middle
  simp only [Nat.even_iff]
  split_ifs <;> omega

theorem from_other (q : ℕ) : Shows collatzStep (3*pivot q+2) (other q) (0,21) := by
  have trace := ordinary_profile 12 (54*q) 16415
  rw [show shortcutProfile 12 16415=(9,78887) by decide +kernel] at trace
  change (collatzStep^[21]) (4096*(54*q)+16415)=19683*(54*q)+78887 at trace
  change 3*pivot q+2=(collatzStep^[21]) (other q)
  unfold other pivot
  rw [show 221184*q=4096*(54*q) by ring,trace]
  ring

def chosen (q : ℕ) (second : Bool) := if second then other q else pivot q/2
def times (r : ℕ) (second : Bool) := if second then (2*r+30,2*r+22) else (2*r+29,2*r)

/-- Both schedules save two ordinary steps on each side relative to
adding the clocks. The equations alone do not claim a first contact. -/
theorem clocks {q r u : ℕ} (run : pivot q+1=2^r*u) (odd : u%2=1) :
    let side := branch r u
    0<chosen q side ∧ chosen q side<source q ∧
      Shows collatzStep (source q) (chosen q side) (times r side) := by
  have height := end_eq run
  have parity := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=r) |>.mul
    (Nat.odd_iff.mpr odd)))
  have long : 0<r := by
    by_contra! small
    rw [show r=0 by omega,pow_zero,one_mul] at run
    unfold pivot at run
    omega
  by_cases yes : (3^r*u)%4=3
  · have bit : branch r u=true := by simp [branch,yes]
    simp only [bit,chosen,times,ite_true]
    refine ⟨by unfold other;omega,by unfold other source;omega,?_⟩
    have next : Shows collatzStep (pivot q) (3*pivot q+2) (2*r+2,2*r+1) :=
      once_time run (by omega)
    have used := ((from_pivot q).joined next).joined (from_other q)
    rw [show join (join (30,2) (2*r+2,2*r+1)) (0,21)=(2*r+30,2*r+22) by
      simp only [join,Prod.mk.injEq];omega] at used
    exact used
  have bit : branch r u=false := by simp [branch,yes]
  simp only [bit,chosen,times,Bool.false_eq_true,ite_false]
  refine ⟨by unfold pivot;omega,by unfold pivot source;omega,?_⟩
  have next : Shows collatzStep (pivot q) (pivot q/2) (2*r+1,2*r) :=
    twice_time run (by omega)
  have used := (from_pivot q).joined next
  rw [show join (30,2) (2*r+1,2*r)=(2*r+29,2*r) by
    simp only [join,Prod.mk.injEq];omega] at used
  exact used

theorem lower (q : ℕ) : Lower (source q) := by
  obtain ⟨r,u,odd,run⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : pivot q+1≠0)
  obtain ⟨pos,low,hit⟩ := clocks run (Nat.odd_iff.mp odd)
  exact ⟨_,pos,low,_,_,hit⟩

end CollatzMarks.Stitch
