import CollatzMarks.PairArrival.Partner

/-! A ternary residue of zero or one controls
all paths into the top of a rise, with no bound on incoming halvings. -/
namespace CollatzMarks.PairArrival
open AfterTurn IntervalMap ExitBudget Incoming Reverse
open private profile_end envelope from CollatzMarks.Window

variable {k r d p j A b : ℕ}

theorem from_zero (t : ℕ) : shortcutProfile t 0=(0,0) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [shortcutProfile,shortcut,oddUpdate,ih]

/-- A positive lower endpoint rules out the zero trajectory. The
envelope controls the only remaining small starting value. -/
theorem small_fence {a : ℕ} (low : a≤1) (le : a≤b) (slope : 1≤A)
    (scale : b+1=A*(a+1)) : Fence a b 1 A := by
  refine ⟨le,slope,by rw [one_mul,scale];exact Nat.mul_le_mul_left _ (by omega),?_⟩
  intro x hx t _ e first last
  have same : x=a := by
    by_contra no
    have x0 : x=0 := by omega
    rw [x0,from_zero] at first
    exact (show 0<3^e*b by exact Nat.mul_pos (by positivity) (by omega)).not_ge first
  refine ⟨same,?_⟩
  subst x
  have bound := (envelope t a).1
  rw [←profile_end] at bound
  rw [one_mul]
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<a+1)
  refine bound.trans ((Nat.mul_le_mul_left _ last).trans ?_)
  rw [scale]
  exact le_of_eq (by ring)

/-- The incoming path need not have the same time as the target.
The comparison point k is held fixed even for the target 2*k+1. -/
theorem at_top {n : ℕ} (pos : 0<r) (low : k%3^d≤1) (slope : 1≤A)
    (scale : n+1=A*(k+1)) (rise : 2^r∣n+1)
    (hit : (collatzStep^[j]) p=endValue n r) (cost : oddMoves p j≤r+d) : k≤p := by
  have res : endValue n r%3≠1 := by
    obtain ⟨u,eq⟩ := rise
    have h := end_eq eq
    have div : 3∣3^r*u := dvd_mul_of_dvd_left (dvd_pow_self _ pos.ne') _
    omega
  obtain ⟨s,len,trace⟩ := finish res hit
  have fee := (profile_bill s p).1
  unfold Thin.odds at fee
  rw [len] at fee
  let a := k%3^d
  let v := 3^d*(k/3^d)
  let b := A*(a+1)-1
  have eq : v+a=k := Nat.div_add_mod k _
  have big := Nat.le_mul_of_pos_left (a+1) slope
  have one : b+1=A*(a+1) := Nat.sub_add_cancel (by omega)
  have start : A*v+b=n := by rw [←eq,Nat.add_assoc,Nat.mul_add,←one] at scale;omega
  have yes := small_fence (b:=b) low (by change a≤b;omega) slope one
  have div : 3^((shortcutProfile s p).1-r)∣A*v :=
    dvd_mul_of_dvd_right ((pow_dvd_pow 3 (show (shortcutProfile s p).1-r≤d by omega)).trans
      (dvd_mul_right _ _)) _
  have rule := yes.no_short (p:=p) (i:=r) (by rwa [start]) div
    (by rw [start,end_rise rise,trace])
  rwa [one_mul,eq] at rule

/-- At this cost a visit by p certifies that p is at least k. -/
def Stops (k limit y p : ℕ) := ∀ j, (collatzStep^[j]) p=y → oddMoves p j≤limit → k≤p

def Guard (k limit y : ℕ) := ∀ p, Stops k limit y p

variable {x : ℕ}

theorem Stops.halve (ok : Stops k d (2*x) p) (high : k≤x) (single : x%2=1 ∨ x%3=2) :
    Stops k d x p := by
  intro j hit fee
  cases j with
  | zero => rw [Function.iterate_zero_apply] at hit;omega
  | succ j =>
    rw [Function.iterate_succ_apply',collatzStep] at hit
    rw [oddMoves] at fee
    split at hit
    · rename_i even
      rw [Nat.even_iff] at even
      exact ok j (by omega) (by omega)
    rename_i odd
    rw [Nat.even_iff] at odd
    omega

/-- At an odd update, consider both possible last edges of the incoming path. -/
theorem Stops.join (left : Stops k d x p) (right : Stops k (d+1) (2*(3*x+1)) p) (high : k≤x) :
    Stops k (d+1) (3*x+1) p := by
  intro j hit fee
  cases j with
  | zero => rw [Function.iterate_zero_apply] at hit;omega
  | succ j =>
    rw [Function.iterate_succ_apply',collatzStep] at hit
    rw [oddMoves] at fee
    split at hit
    · rename_i even
      rw [Nat.even_iff] at even
      exact right j (by omega) (by omega)
    rename_i odd
    rw [Nat.even_iff] at odd
    rw [oddUpdate,if_neg odd] at fee
    exact left j (by omega) (by omega)

end CollatzMarks.PairArrival
