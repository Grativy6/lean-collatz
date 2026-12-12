import CollatzMarks.Mixed.Delay

/-! Recover a time and a partner from the length of the next run.
The selected witness need not be the first meeting or the only partner. -/
namespace CollatzMarks.Mixed
open IntervalMap ExitBudget Reverse AfterTurn

def sender (q : ℕ) := 27648*q + 22247
def branch (r u : ℕ) : Bool := (3^r*u)%4 == 3

variable {x q r u : ℕ}

private theorem twice_time (start : x+1=2^r*u) (deep : endValue x r%4=0) :
    (collatzStep^[2*r+1]) x=(collatzStep^[2*r]) (x/2) := by
  cases r with
  | zero =>
    change x%4=0 at deep
    simp [collatzStep,Nat.even_iff,show x%2=0 by omega]
  | succ r =>
    rw [pow_succ',Nat.mul_assoc] at start
    obtain ⟨p,eq⟩ : ∃ p, x=2*p+1 := ⟨x/2,by omega⟩
    subst x
    have a := adjacent (p:=p) (r:=r) ⟨u,by rw [pow_succ',Nat.mul_assoc,start]⟩
    rw [show (2*p+1)/2=p by omega,Nat.mul_succ,
        Function.iterate_succ_apply',Function.iterate_succ_apply' collatzStep (2*r+1) p,
        Function.iterate_succ_apply' collatzStep (2*r) p]
    change collatzStep (endValue (2*p+1) (r+1))=collatzStep (collatzStep (endValue p r))
    simp only [collatzStep,Nat.even_iff]
    split_ifs <;> omega

private theorem once_time (start : x+1=2^r*u) (shallow : endValue x r%4=2) :
    (collatzStep^[2*r+2]) x=(collatzStep^[2*r+1]) (3*x+2) := by
  have eq := (first_contact start shallow).1
  rw [Function.iterate_succ_apply,show collatzStep (2*x)=x by simp [collatzStep],
    show 2*r+3=2*r+1+2 by omega,Function.iterate_add_apply collatzStep (2*r+1) 2] at eq
  have two : (collatzStep^[2]) (2*x+1)=3*x+2 := by
    have c := ordinary_shortcut (2*x+1)
    rw [oddUpdate,if_neg (by omega),PairArrival.head] at c
    exact c
  rwa [two] at eq

theorem transfer (q : ℕ) :
    (collatzStep^[18]) (sender q)=3*entry q+2 := by
  have hit := ordinary_profile 10 (27*q) 22247
  rw [show shortcutProfile 10 22247=(8,142550) by decide +kernel] at hit
  change (collatzStep^[18]) (1024*(27*q)+22247)=6561*(27*q)+142550 at hit
  unfold sender entry
  rw [show 27648*q=1024*(27*q) by ring,hit]
  ring

def picked (q : ℕ) (right : Bool) := if right then sender q else entry q/2
def clock (r : ℕ) (right : Bool) := if right then 2*r+27 else 2*r+26
def other (r : ℕ) (right : Bool) := if right then 2*r+19 else 2*r

theorem timed (run : entry q+1=2^r*u) (odd : u%2=1) :
    let b := branch r u
    0 < picked q b ∧ picked q b < source q ∧
      (collatzStep^[clock r b]) (source q) = (collatzStep^[other r b]) (picked q b) := by
  have height := end_eq run
  have residue := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=r)).mul
    (Nat.odd_iff.mpr odd))
  by_cases yes : (3^r*u)%4=3
  · simp only [branch,yes,beq_self_eq_true,picked,clock,other,ite_true]
    refine ⟨by unfold sender;omega,by unfold sender source;omega,?_⟩
    rw [show 2*r+27=2*r+2+25 by omega,show 2*r+19=2*r+1+18 by omega,
      Function.iterate_add_apply,Function.iterate_add_apply collatzStep (2*r+1) 18,
      transfer,(initial q).1]
    exact once_time run (by omega)
  have off : branch r u=false := by simp [branch,yes]
  simp only [off,picked,clock,other,Bool.false_eq_true,ite_false]
  refine ⟨by unfold entry;omega,by unfold entry source;omega,?_⟩
  rw [show 2*r+26=2*r+1+25 by omega,Function.iterate_add_apply,(initial q).1]
  exact twice_time run (by omega)

end CollatzMarks.Mixed
