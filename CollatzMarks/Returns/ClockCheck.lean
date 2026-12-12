import CollatzMarks.Cluster.Step

/-! An affine certificate for ordinary and grouped clock readings.
Every price is measured in ordinary steps using Cluster.clock. -/
namespace CollatzMarks.ClockCheck

open Cluster
open private twos_pow from CollatzMarks.Trade

def move (grouped : Bool) : ℕ → ℕ := if grouped then jump else collatzStep

def fee (grouped : Bool) (x : ℕ) := if grouped then index x+2 else 1

def elapsed (g : Bool) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | t+1,x => fee g x + elapsed g t (move g x)

theorem replay (g : Bool) (t x : ℕ) :
    (collatzStep^[elapsed g t x]) x = ((move g)^[t]) x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have step : (collatzStep^[fee g x]) x=move g x := by
      cases g
      · rfl
      · exact clock x
    rw [elapsed,Nat.add_comm,Function.iterate_add_apply,step,ih,Function.iterate_succ_apply]

structure Line where
  a : ℕ
  b : ℕ
deriving DecidableEq

namespace Line

def eval (l : Line) (z : ℕ) := l.a*z+l.b

def power (l : Line) := (Trade.twos (l.b+1)).1

def ready (g : Bool) (l : Line) : Prop :=
  if g then 2^l.power*4 ∣ l.a else 2 ∣ l.a

instance (g : Bool) (l : Line) : Decidable (ready g l) := by unfold ready;split <;> infer_instance

def step (g : Bool) (l : Line) : Line :=
  if g then
    let (e,u) := Trade.twos (l.b+1)
    ⟨3^extra (3^e*u) * (3^e * (l.a/(2^e*4))),jump l.b⟩
  else
    ⟨if l.b%2=0 then l.a/2 else 3*l.a,collatzStep l.b⟩

theorem times {g : Bool} {l : Line} (valid : ready g l) (z : ℕ) :
    move g (l.eval z)=(step g l).eval z ∧ fee g (l.eval z)=fee g l.b := by
  cases g
  · obtain ⟨k,eq⟩ := (show 2 ∣ l.a from valid)
    have h : l.a*z = 2*(k*z) := by rw [eq,Nat.mul_assoc]
    have half : l.a/2=k := by omega
    simp only [half,eval,move,step,fee,Bool.false_eq_true,if_false,and_true,collatzStep,Nat.even_iff]
    split_ifs <;> first | omega | ring
  · obtain ⟨e,u,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : l.b+1 ≠ 0)
    have div : 2^e*4 ∣ l.a := by
      simpa only [ready,power,fac,twos_pow odd,if_true] using valid
    let k := l.a/(2^e*4)
    have scale : l.a=2^e*4*k := (Nat.mul_div_cancel' div).symm
    have start : l.eval z+1=2^e*(4*(k*z)+u) := by
      rw [eval,Nat.add_assoc,fac,scale]
      ring
    have unit : Odd (4*(k*z)+u) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp odd;omega)
    obtain ⟨c,t⟩ := decode fac odd
    obtain ⟨d,f⟩ := decode start unit
    have lift : 3^e*(4*(k*z)+u)=3^e*u+4*(3^e*k*z) := by ring
    have same : extra (3^e*(4*(k*z)+u))=extra (3^e*u) := by
      rw [lift,extra,extra,Nat.add_mul_mod_self_left]
    rw [same,lift,Nat.mul_add,Nat.mul_left_comm _ 4,←t] at f
    rw [same] at d
    refine ⟨?_,by simp only [fee,d,c]⟩
    simp only [move,step,if_true,fac,twos_pow odd,eval]
    change jump (l.eval z)=3^extra (3^e*u)*(3^e*k)*z+jump l.b
    rw [Nat.mul_assoc (3^extra (3^e*u)) (3^e*k)]
    omega

def apart (x y : Line) := (x.a≤y.a ∧ x.b<y.b) ∨ (y.a≤x.a ∧ y.b<x.b)

instance (x y : Line) : Decidable (apart x y) := by unfold apart;infer_instance

theorem ne {x y : Line} (sep : x.apart y) (z : ℕ) : x.eval z ≠ y.eval z := by
  unfold eval
  rcases sep with h|h <;> have := Nat.mul_le_mul_right z h.1 <;> omega

end Line

/-- Check a nonempty trace through the penultimate value. Disjoint
affine lines ensure that the endpoint never occurred earlier. -/
def check (g : Bool) (last goal : Line) : ℕ → ℕ → Line → Bool
  | t,n,x =>
    decide (Line.ready g x ∧ x.apart goal) &&
    match t with
    | 0 => decide (x=last ∧ Line.step g x=goal ∧ fee g x.b=n)
    | i+1 => decide (fee g x.b≤n) && check g last goal i (n-fee g x.b) (Line.step g x)

theorem sound {g : Bool} {x p y : Line} {t n : ℕ} (test : check g p y t n x = true) (z : ℕ) :
    ((move g)^[t]) (x.eval z)=p.eval z ∧
    ((move g)^[t+1]) (x.eval z)=y.eval z ∧ elapsed g (t+1) (x.eval z)=n ∧
    ∀ j≤t, ((move g)^[j]) (x.eval z)≠y.eval z := by
  induction t generalizing x n with
  | zero =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨ok,sep⟩,rfl,rfl,rfl⟩ := test
    obtain ⟨same,cost⟩ := Line.times ok z
    refine ⟨rfl,same,by rw [elapsed,cost,elapsed,Nat.add_zero],fun j le => ?_⟩
    rw [show j=0 by omega,Function.iterate_zero_apply]
    exact Line.ne sep z
  | succ t ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨ok,sep⟩,bound,tail⟩ := test
    obtain ⟨same,cost⟩ := Line.times ok z
    obtain ⟨a,b,h,avoids⟩ := ih tail
    refine ⟨by rwa [Function.iterate_succ_apply,same],
      by rwa [Function.iterate_succ_apply,same],?_,fun j le => ?_⟩
    · rw [elapsed,same,cost,h]
      omega
    · cases j with
      | zero => exact Line.ne sep z
      | succ j =>
        rw [Function.iterate_succ_apply,same]
        exact avoids j (by omega)

private theorem later {f : ℕ → ℕ} {x y i j : ℕ} (d : ℕ) (h : (f^[i]) x=(f^[j]) y) :
    (f^[d+i]) x=(f^[d+j]) y := by rw [Function.iterate_add_apply,Function.iterate_add_apply,h]

/-- The times i and j count observations. The cost n counts ordinary
steps on each side, not the sum across the two sides. -/
structure Sharp (g : Bool) (x y i j n w : ℕ) : Prop where
  first : ((move g)^[i]) x=w
  second : ((move g)^[j]) y=w
  firstCost : elapsed g i x=n
  secondCost : elapsed g j y=n
  only : ∀ a ≤ i, ∀ b ≤ j, ((move g)^[a]) x=((move g)^[b]) y ↔ a=i ∧ b=j

theorem Sharp.ordinary {g : Bool} {x y i j n w : ℕ} (h : Sharp g x y i j n w) :
    (collatzStep^[n]) x=w ∧ (collatzStep^[n]) y=w := by
  exact ⟨by rw [←h.firstCost,replay,h.first],by rw [←h.secondCost,replay,h.second]⟩

theorem sharp {g : Bool} {x y p q w : Line} {i j n : ℕ}
    (a : check g p w i n x = true) (b : check g q w j n y = true) (diff : p.apart q)
    (z : ℕ) : Sharp g (x.eval z) (y.eval z) (i+1) (j+1) n (w.eval z) := by
  obtain ⟨pa,ea,ta,avoidA⟩ := sound a z
  obtain ⟨pb,eb,tb,avoidB⟩ := sound b z
  refine ⟨ea,eb,ta,tb,fun r hr s hs => ?_⟩
  constructor
  · intro hit
    rcases lt_trichotomy (i+1-r) (j+1-s) with lt|eq|gt
    · have e := later (i+1-r) hit
      rw [Nat.sub_add_cancel hr,ea] at e
      exact False.elim (avoidB _ (by omega) e.symm)
    · by_cases stop : r=i+1
      · exact ⟨stop,by omega⟩
      have e := later (i-r) hit
      rw [show i-r+r=i by omega,show i-r+s=j by omega,pa,pb] at e
      exact False.elim (Line.ne diff z e)
    · have e := later (j+1-s) hit
      rw [Nat.sub_add_cancel hs,eb] at e
      exact False.elim (avoidA _ (by omega) e)
  · rintro ⟨rfl,rfl⟩
    exact ea.trans eb.symm


end CollatzMarks.ClockCheck
