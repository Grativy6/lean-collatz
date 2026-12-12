import CollatzMarks.Mirror.Transfer
import CollatzMarks.Alternates.Tight

/-! At the minimum price a prefix reaching an odd observation has no
spare halving, except the one forced by a marked start. -/
namespace CollatzMarks.Mirror
open Reverse
open private budget_growth from CollatzMarks.MovingWindow

/-- Any one excess halving limits the gain. Its location is unrestricted. -/
theorem spare {p i x s : ℕ} (go : (collatzStep^[i]) p=x) (odd : x%2=1)
    (bill : oddMoves p i=s) (late : 2*s < i) :
    2^(s+1)*(x+1) ≤ 3^s*(p+2) := by
  induction i using Nat.strong_induction_on generalizing p s with
  | h i ih =>
    obtain _|i := i
    · omega
    by_cases e : p%2=0
    · rw [Function.iterate_succ_apply] at go
      rw [Nat.add_comm i 1,oddMoves_add,Function.iterate_one,
        show oddMoves p 1=0 by simp [oddMoves,oddUpdate,e],zero_add] at bill
      have h := budget_growth bill.le
      rw [go,weight,if_neg (by omega)] at h
      have start : 2*weight (collatzStep p)≤p+2 := by
        rw [collatzStep,if_pos (Nat.even_iff.mpr e),weight]
        split <;> omega
      calc
        _ = 2*(2^s*(x+1)) := by rw [pow_succ',Nat.mul_assoc]
        _ ≤ 2*(3^s*weight (collatzStep p)) := Nat.mul_le_mul_left _ h
        _ = 3^s*(2*weight (collatzStep p)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ start
    · have op : collatzStep p=3*p+1 := by
        rw [collatzStep,if_neg (mt Nat.even_iff.mp e)]
      obtain _|j := i
      · rw [Function.iterate_one,op] at go;omega
      let q := (3*p+1)/2
      obtain ⟨first,cost⟩ := LongReturn.cut (p:=p) (x:=q) (a:=1) (by decide)
        (by unfold q;norm_num;omega)
      change (collatzStep^[2]) p=q at first
      change oddMoves p 2=1 at cost
      rw [show j+1+1=j+2 by omega,Function.iterate_add_apply,first] at go
      rw [show j+1+1=2+j by omega,oddMoves_add,cost,first] at bill
      obtain _|k := s
      · omega
      have h := ih j (by omega) go (by omega : oddMoves q j=k) (by omega)
      have start : 2*(q+2)≤3*(p+2) := by unfold q;omega
      calc
        _ = 2*(2^(k+1)*(x+1)) := by rw [pow_succ' 2 (k+1),Nat.mul_assoc]
        _ ≤ 2*(3^k*(q+2)) := Nat.mul_le_mul_left _ h
        _ = 3^k*(2*(q+2)) := by ring
        _ ≤ 3^k*(3*(p+2)) := Nat.mul_le_mul_left _ start
        _ = _ := by rw [pow_succ,Nat.mul_assoc]

/-- v is the residual quotient after the compulsory run of single
cuts. The marked case begins with a two-cut. -/
def Origin (b : Bool) (s v p : ℕ) : Prop :=
  if b then p%12=5 ∧ 3*p+5=4*2^(s-1)*v else p+1=2^s*v

theorem Origin.unique {b : Bool} {s v p q : ℕ}
    (hp : Origin b s v p) (hq : Origin b s v q) : p=q := by
  cases b <;> simp only [Origin,Bool.false_eq_true,if_true,if_false] at hp hq <;> omega

private theorem tight_quotient {p i x s : ℕ} (go : (collatzStep^[i]) p=x)
    (odd : x%2=1) (bill : oddMoves p i=s) (short : i ≤ 2*s) :
    i=2*s ∧ ∃ v, x+1=3^s*v ∧ p+1=2^s*v := by
  have eq : i=2*s := le_antisymm short (Alternates.spacing_end (by rw [go];exact odd) bill)
  subst i
  have bal := Alternates.tight odd go bill
  have cp := ((by decide : Nat.Coprime 3 2).pow_left s).pow_right s
  obtain ⟨v,hv⟩ := cp.dvd_of_dvd_mul_left (show 3^s∣2^s*(x+1) by rw [bal];exact dvd_mul_right ..)
  refine ⟨rfl,v,hv,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^s)
  rw [←bal,hv,Nat.mul_left_comm]

/-- A height strictly above two thirds of the available gain forces
both the clock and the starting equation. -/
theorem forced_prefix {b : Bool} {p w i x s : ℕ} (small : p<w) (wo : w%2=1)
    (mark : b=true → p%12=5) (go : (collatzStep^[i]) p=x) (odd : x%2=1)
    (bill : oddMoves p i=s) (pos : 0<s)
    (high : 2*3^s*w < 3*(fee b*2^s*(x+1))) :
    i=2*s+b.toNat ∧ ∃ v, x+1=3^(s-b.toNat)*v ∧ Origin b s v p := by
  cases b with
  | false =>
    have short : i ≤ 2*s := by
      by_contra! over
      have bound := spare go odd bill over
      have live : 0<p := by
        by_contra! h
        rw [show p=0 by omega,Function.iterate_fixed (by decide : collatzStep 0=0)] at go
        omega
      have low := Nat.mul_le_mul_left (3^s) (by omega : 3*(p+2)≤4*w)
      rw [show fee false=1 by rfl,one_mul] at high
      rw [pow_succ'] at bound
      rw [Nat.mul_left_comm (3^s) 3,Nat.mul_left_comm (3^s) 4] at low
      rw [Nat.mul_assoc] at high bound
      omega
    exact tight_quotient go odd bill short
  | true =>
    have hp := mark rfl
    let z := (3*p+1)/4
    have start : 3*p+1=4*z := by unfold z;omega
    obtain ⟨step,one⟩ := LongReturn.cut (a:=2) (by decide) start
    change (collatzStep^[3]) p=z at step
    change oddMoves p 3=1 at one
    have first : 3 ≤ i := by
      by_contra! h
      have a : collatzStep p=3*p+1 := by rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
      have two : (collatzStep^[2]) p=(3*p+1)/2 := by
        change collatzStep (collatzStep p)=_
        rw [a,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
      rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
      · rw [oddMoves] at bill;omega
      · rw [Function.iterate_one,a] at go;omega
      · rw [two] at go;omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le first
    obtain _|k := s
    · omega
    rw [oddMoves_add,one,step] at bill
    rw [Nat.add_comm 3,Function.iterate_add_apply,step] at go
    have paid : oddMoves z j=k := by omega
    have short : j≤2*k := by
      by_contra! over
      have bound := spare go odd paid over
      have low := bound.trans (Nat.mul_le_mul_left _ (by omega : z+2≤w))
      rw [show fee true=2 by rfl,pow_succ 3 k] at high
      have cmp : 2*3^(k+1)*w < 2*3^(k+1)*w := calc
        _ < 3*(2*2^(k+1)*(x+1)) := by rw [pow_succ 3 k];exact high
        _ = 6*(2^(k+1)*(x+1)) := by ring
        _ ≤ 6*(3^k*w) := Nat.mul_le_mul_left _ low
        _ = _ := by rw [pow_succ 3 k];ring
      exact cmp.false
    obtain ⟨time,v,hv,eq⟩ := tight_quotient go odd paid short
    refine ⟨by simp;omega,v,hv,?_⟩
    change p%12=5 ∧ 3*p+5=4*2^k*v
    rw [Nat.mul_assoc,←eq]
    exact ⟨hp,by omega⟩

end CollatzMarks.Mirror
