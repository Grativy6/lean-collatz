import CollatzMarks.Mirror.Rising
import CollatzMarks.Mirror.Uniform

/-! A necessary test on the mirror clock alone. The first r odd updates
of the rising path force the last r odd updates of its smaller partner
to carry a copy of a path ending at four. -/
namespace CollatzMarks.Mirror
open Reverse
open private weight_le budget_growth from CollatzMarks.MovingWindow

/-- Every odd update of the mirror at least doubles its input. -/
private theorem crude (a t : ℕ) :
    2^(count a t)*a ≤ 2^(t-count a t)*(minusStep^[t]) a := by
  induction t generalizing a with
  | zero => simp [count]
  | succ t ih =>
    have step := ih (minusStep a)
    have limit := count_le (minusStep a) t
    rw [count,Function.iterate_succ_apply]
    by_cases e : a%2=0
    · rw [oddUpdate,if_pos e,zero_add,
        show t+1-count (minusStep a) t=t-count (minusStep a) t+1 by omega,
        pow_succ',Nat.mul_assoc]
      refine le_trans ?_ (Nat.mul_le_mul_left 2 step)
      rw [Nat.mul_left_comm 2,show 2*minusStep a=a by rw [minusStep,if_pos e];omega]
    · rw [oddUpdate,if_neg e,Nat.add_comm 1,Nat.add_sub_add_right,pow_succ,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (show 2*a≤minusStep a by rw [minusStep,if_neg e];omega)).trans step

/-- A checkpoint has one more compulsory halving at its start. -/
def fee (marked : Bool) : ℕ := if marked then 2 else 1

/-- A fresh meeting after the r-th rising odd move. The budget r+s
counts odd updates on the smaller partner's own clock. -/
def Possible (marked : Bool) (r s : ℕ) : Prop :=
  0<r ∧ ∃ w p j, p<w ∧ (marked=true → p%12=5) ∧
    2^r∣w+1 ∧ fresh w p (2*r-1) j ∧ oddMoves p j ≤ r+s

/-- The inequality uses the mirror's total number of halvings t−r.
Their individual locations do not enter the comparison. -/
def Qualifies (marked : Bool) (r s a t : ℕ) : Prop :=
  3≤a ∧ a%2=1 ∧ (minusStep^[t]) a=4 ∧ count a t=r ∧
    fee marked * 2^s * (2^(t-r)*4) < 3^s * 2^r

private theorem prefix_price {marked : Bool} {p w i s : ℕ} (small : p<w)
    (startOdd : w%2=1) (mark : marked=true → p%12=5)
    (ends : ((collatzStep^[i]) p)%2=1) (paid : 0<oddMoves p i) (cap : oddMoves p i≤s) :
    fee marked * 2^s * ((collatzStep^[i]) p+1) ≤ 3^s*w := by
  cases marked with
  | false =>
    have bill := budget_growth cap
    rw [weight,if_neg (by omega)] at bill
    rw [show fee false=1 by rfl,one_mul]
    exact bill.trans (Nat.mul_le_mul_left _ ((weight_le p).trans (by omega)))
  | true =>
    have hp := mark rfl
    have a : collatzStep p=3*p+1 := by
      rw [collatzStep,if_neg (by rw [Nat.even_iff];omega)]
    have second : (collatzStep^[2]) p=(3*p+1)/2 := by
      change collatzStep (collatzStep p)=_
      rw [a,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
    have charge : 4*weight ((collatzStep^[2]) p)≤3*w := by
      rw [second,weight,if_pos (by omega : (3*p+1)/2%2=0)]
      omega
    have one : oddMoves p 2=1 := by
      rw [oddMoves,oddMoves,oddMoves,Function.iterate_one,Function.iterate_zero_apply,a,
          oddUpdate,if_neg (by omega : ¬p%2=0),oddUpdate,if_pos (by omega : (3*p+1)%2=0)]
    have two : 2 ≤ i := by
      by_contra! no
      rcases show i=0 ∨ i=1 by omega with rfl|rfl
      · rw [oddMoves] at paid;omega
      · rw [Function.iterate_one,a] at ends;omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le two
    obtain _|s := s
    · omega
    rw [oddMoves_add,one] at cap
    have bill := budget_growth (by omega : oddMoves ((collatzStep^[2]) p) k ≤ s)
    rw [Nat.add_comm 2,Function.iterate_add_apply] at ends ⊢
    rw [weight,if_neg (by omega)] at bill
    rw [show fee true=2 by rfl,pow_succ,pow_succ]
    calc
      _ = 4*(2^s*((collatzStep^[k]) ((collatzStep^[2]) p)+1)) := by ring
      _ ≤ 4*(3^s*weight ((collatzStep^[2]) p)) := Nat.mul_le_mul_left _ bill
      _ = 3^s*(4*weight ((collatzStep^[2]) p)) := by ring
      _ ≤ 3^s*(3*w) := Nat.mul_le_mul_left _ charge
      _ = _ := by ring

/-- The elementary estimate uses the suffix length. The other estimate
works at every ternary depth once the binary rise is long enough. -/
def Covered (r d : ℕ) : Prop :=
  (2*(r+d)+1)*(2^r)^6 ≤ (3^r)^6 ∨ 2^112*2^r ≤ 3^r

theorem Covered.mono {r d e : ℕ} (cover : Covered r d) (le : e≤d) : Covered r e := by
  rcases cover with bound|bound
  · exact .inl ((Nat.mul_le_mul_right _ (by omega : 2*(r+e)+1≤2*(r+d)+1)).trans bound)
  exact .inr bound

theorem all_depths {r : ℕ} (large : 192≤r) (d : ℕ) : Covered r d := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  right
  rw [pow_add,pow_add 3,←Nat.mul_assoc]
  exact Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_left (by decide) j)

theorem first_trit {r : ℕ} (pos : 0<r) : Covered r 1 := by
  left
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => decide
    | succ r =>
      have h := ih (by omega)
      rw [pow_succ 2 (r+1),pow_succ 3 (r+1),mul_pow,mul_pow]
      calc
        _ = ((2*(r+1+1+1)+1)*2^6)*(2^(r+1))^6 := by ring
        _ ≤ ((2*(r+1+1)+1)*3^6)*(2^(r+1))^6 := Nat.mul_le_mul_right _ (by omega)
        _ = (2*(r+1+1)+1)*(2^(r+1))^6*3^6 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h

/-- Keep the d extra threes in w+1 when looking for the original meeting. -/
def Retained (marked : Bool) (r d k : ℕ) : Prop :=
  0<r ∧ ∃ w p j, p<w ∧ (marked=true → p%12=5) ∧
    2^r*3^d∣w+1 ∧ fresh w p (2*r-1) j ∧ oddMoves p j ≤ k

private theorem paid_seed {a t r d : ℕ} (cover : Covered r d)
    (price : count a t=r+d) (go : (minusStep^[t]) a=4) :
    2^r*3^d*a ≤ 2^(t-(r+d))*4 := by
  let D := 2^(t-(r+d))*4
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^r)
  rw [show 3^r*(2^r*3^d*a)=2^r*(3^(r+d)*a) by rw [pow_add];ring]
  rcases cover with bound|bound
  · have limit := distortion go
    rw [price] at limit
    apply (Nat.pow_le_pow_iff_left (by decide : 6≠0)).mp
    rw [mul_pow,mul_pow (3^r)]
    calc
      _ ≤ (2^r)^6*((2*(r+d)+1)*D^6) := Nat.mul_le_mul_left _ limit
      _ = (2*(r+d)+1)*(2^r)^6*D^6 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ bound
  have limit := uniform_distortion go
  rw [price] at limit
  exact (Nat.mul_le_mul_left (2^r) limit).trans (by
    rw [Nat.mul_left_comm,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ bound)

/-- Exact strict comparison. The cancellation of the two offsets
matters when the original is small. -/
private theorem scale {a t w x r d u : ℕ} (cover : Covered r d)
    (price : count a t=r+d) (go : (minusStep^[t]) a=4) (base : w+1=2^r*3^d*u)
    (balance : x+a=2^(t-(r+d))*(4*u)) :
    2^(t-(r+d))*4*w < 2^r*3^d*(x+1) := by
  let D := 2^(t-(r+d))*4
  have h := paid_seed cover price go
  have eq : 2^r*3^d*x+2^r*3^d*a=D*w+D := by
    rw [←Nat.mul_add,balance,←Nat.mul_succ,Nat.succ_eq_add_one,base]
    unfold D;ring
  have positive : 0<2^r*3^d := by positivity
  rw [Nat.mul_add,mul_one]
  unfold D at eq
  omega

/-- Take as many mirrored odd moves as the partner and the available
ternary digits both allow. Even exhausting the partner is impossible. -/
private theorem suffix_rate {marked : Bool} {w p b r d s : ℕ} (pos : 0<r)
    (cover : Covered r d) (hd : 2^r*3^d ∣ w+1) (small : p<w)
    (mark : marked=true → p%12=5) (arrive : (collatzStep^[b]) p=4*(collatzStep^[2*r]) w)
    (enough : r+d≤oddMoves p b) (budget : oddMoves p b≤r+d+s) :
    r+d<oddMoves p b ∧ ∃ a t, Qualifies marked (r+d) (s+d) a t := by
  obtain ⟨i,t,parts,odd,ct⟩ := odd_suffix (by omega : 0<r+d) enough
  rw [parts,Nat.add_comm,Function.iterate_add_apply] at arrive
  rw [parts,oddMoves_add,ct] at enough budget ⊢
  let x := (collatzStep^[i]) p
  let y := (collatzStep^[2*r]) w
  have long := (dvd_mul_right (2^r) (3^d)).trans hd
  have eq : 2^r*(y+1)=3^r*(w+1) := row long
  obtain ⟨u,hu⟩ := hd
  have yu : y+1=3^(r+d)*u := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r)
    rw [eq,hu,pow_add];ring
  obtain ⟨a,big,go,price,balance⟩ := (opposite yu).mp ⟨arrive,ct⟩
  have par : a%2=1 := by
    have even := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 2∣4) u) (2^(t-(r+d)))
    omega
  have cmp := scale cover price go hu balance
  have paid : 0<oddMoves p i := by
    by_contra! zero
    have bound := budget_growth zero
    rw [pow_zero,pow_zero,one_mul,one_mul,weight,if_neg (by omega)] at bound
    have lo := (Nat.le_mul_of_pos_right (2^r*3^d) (by omega : 0<a)).trans (paid_seed cover price go)
    have lim : x+1≤w := bound.trans ((weight_le p).trans (by omega))
    exact cmp.not_ge ((Nat.mul_le_mul_left _ lim).trans (Nat.mul_le_mul_right _ lo))
  refine ⟨by omega,a,t,big,par,go,price,?_⟩
  have wo : w%2=1 := by have := (dvd_pow_self 2 pos.ne').trans long;omega
  have before := prefix_price (s:=s) small wo mark odd paid (by omega)
  have positive : 0<fee marked := by cases marked <;> decide
  have bound : fee marked*2^s*(2^(t-(r+d))*4)<3^s*(2^r*3^d) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=w)
    calc
      _ = fee marked * 2^s * (2^(t-(r+d))*4*w) := by ring
      _ < fee marked * 2^s * (2^r*3^d*(x+1)) := Nat.mul_lt_mul_of_pos_left cmp (by positivity)
      _ = 2^r*3^d*(fee marked * 2^s * (x+1)) := by ring
      _ ≤ 2^r*3^d*(3^s*w) := Nat.mul_le_mul_left _ before
      _ = _ := by ring
  rw [pow_add 2 s,pow_add 3 s,pow_add 2 r]
  convert Nat.mul_lt_mul_of_pos_right bound (Nat.two_pow_pos d) using 1 <;> ring

theorem retained_required {marked : Bool} {r d k : ℕ} (cover : Covered r d)
    (ok : Retained marked r d k) :
    r+d<k ∧ ∃ a t, Qualifies marked (r+d) (k-r) a t := by
  obtain ⟨pos,w,p,j,small,mark,hd,first,budget⟩ := ok
  have long := (dvd_mul_right (2^r) (3^d)).trans hd
  have entry : fits w w r (oddMoves p j) ∧ ∃ b, j=b+1 ∧
      (collatzStep^[b]) p=4*(collatzStep^[2*r]) w ∧ oddMoves p b=oddMoves p j := by
    cases r with
    | zero => omega
    | succ h =>
      rw [show 2*(h+1)-1=2*h+1 by omega] at first
      exact enter le_rfl small long first
  obtain ⟨⟨enough,_⟩,b,_,arrive,cost⟩ := entry
  have deep : r+d<oddMoves p b := by
    by_contra! short
    let e := oddMoves p b-r
    have sum : r+e=oddMoves p b := by unfold e;omega
    have le : e≤d := by omega
    have digits := (Nat.mul_dvd_mul_left (2^r) (pow_dvd_pow 3 le)).trans hd
    have := (suffix_rate (s:=0) pos (cover.mono le) digits small mark arrive sum.le (by omega)).1
    omega
  obtain ⟨_,a,t,h⟩ := suffix_rate (s:=k-(r+d)) pos cover hd small mark arrive deep.le (by omega)
  rw [show k-(r+d)+d=k-r by omega] at h
  exact ⟨by omega,a,t,h⟩

theorem required {marked : Bool} {r s : ℕ} (ok : Possible marked r s) :
    0<s ∧ ∃ a t, Qualifies marked r s a t := by
  have h := retained_required ((first_trit ok.1).mono (Nat.zero_le _))
    (show Retained marked r 0 (r+s) by simpa [Retained,Possible] using ok)
  simpa using h

end CollatzMarks.Mirror
