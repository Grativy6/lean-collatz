import CollatzMarks.Alternates.Forced
import CollatzMarks.LongReturn.Route

/-! Slice a fresh meeting at step 51 just before the compulsory
last halving on the partner side. The original stays fixed. -/
namespace CollatzMarks.Alternates
open Reverse Mirror

def base (q : ℕ) := 67287072+71663616*q

theorem given (q : ℕ) :
    original q=start (base q) ∧
    2^17∣raised (base q)+1 ∧ original q%2187=1819 ∧
    4*(collatzStep^[34]) (raised (base q))=target q := by
  have div : 2^17∣raised (base q)+1 := by
    refine ⟨13472610+14348907*q,?_⟩
    unfold raised base;ring
  refine ⟨by unfold original start base;ring,div,by unfold original;omega,?_⟩
  have eq := row div
  change 131072*((collatzStep^[34]) (raised (base q))+1)=129140163*(raised (base q)+1) at eq
  unfold raised base at eq ⊢
  unfold target
  omega

def reaches (q p j : ℕ) := p<original q ∧ fresh (original q) p 51 j

theorem invoice {q p j : ℕ} (hit : reaches q p j) :
    (73≤oddMoves p j ∧ (p%12=5 → 75≤oddMoves p j)) ∧
    ∃ b, j=b+1 ∧ (collatzStep^[b]) p=target q ∧ oddMoves p b=oddMoves p j := by
  obtain ⟨n,div,lane,eq⟩ := given q
  unfold reaches at hit
  rw [n] at hit lane
  have price := screened div lane hit.1 hit.2
  have floor : start (base q)≤raised (base q) := by unfold start raised;omega
  obtain ⟨_,b,clock,meet,ct⟩ := enter (h:=16) floor hit.1 div (transfer (i:=33) hit.2)
  exact ⟨price,b,clock,meet.trans eq,ct⟩

def Can (q p j : ℕ) := reaches q p j ∧ oddMoves p j≤73
def Marked (q p j : ℕ) := reaches q p j ∧ p%12=5 ∧ oddMoves p j≤75

theorem any_prefix {q p j : ℕ} (yes : Can q p j) :
    j=175 ∧ ∃ x, (collatzStep^[92]) x=target q ∧
      oddMoves x 92=32 ∧ 2^41*(x+1)=3^41*(p+1) := by
  obtain ⟨⟨lo,_⟩,b,t,hit,price⟩ := invoice yes.1
  have := yes.2
  obtain ⟨clock,other⟩ := split_route (k:=41) yes.1.1 hit (by omega) (.inl rfl)
  exact ⟨by omega,other⟩

set_option maxHeartbeats 850000 in
theorem mark_prefix {q p j : ℕ} (yes : Marked q p j) :
    j=180 ∧ ∃ x, (collatzStep^[92]) x=target q ∧
      oddMoves x 92=32 ∧ 2^44*(x+1)=3^42*(3*p+5) := by
  obtain ⟨h,mark,hi⟩ := yes
  obtain ⟨⟨_,lo⟩,b,t,hit,price⟩ := invoice (q:=q) (p:=p) (j:=j) h
  have bill := lo mark
  have bound := moves_le p b
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3≤b)
  let a := (3*p+1)/4
  have prep : 3*p+1=4*a := by unfold a;omega
  obtain ⟨first,ct⟩ := LongReturn.cut (a:=2) (x:=a) (by decide) prep
  rw [Nat.add_comm,Function.iterate_add_apply] at hit
  change (collatzStep^[d]) ((collatzStep^[1+2]) p)=target q at hit
  rw [first] at hit
  rw [oddMoves_add,show (collatzStep^[3]) p=a from first,show oddMoves p 3=1 from ct] at price
  have small : a<original q := by
    have := h.1
    unfold original at this ⊢;omega
  obtain ⟨clock,x,endAt,odd,formula⟩ := split_route (k:=42) small hit (by omega) (.inr rfl)
  refine ⟨by omega,x,endAt,odd,?_⟩
  calc
    _ = 4*(2^42*(x+1)) := by ring
    _ = _ := by rw [formula,show 3*p+5=4*(a+1) by omega];ring

end CollatzMarks.Alternates
