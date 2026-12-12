import CollatzMarks
/-! External checks. These are the two unmarked outputs of rise_price.py
with 64 shared bits and the default binary reference. -/
namespace RiseClient
open CollatzMarks CollatzMarks.Mirror CollatzMarks.Reverse
open private avoids misses from CollatzMarks.LongReturn.Demo

def x : ℕ := 25179114192263385739902523275345919
def y : ℕ := 2754649882995929478425141152760070143
def p : ℕ := 22948343326751368909320479018319871
def q : ℕ := 1983682920373319659406297849680363519

private theorem join {w z j : ℕ}
    (hit : (collatzStep^[j+1]) z=(collatzStep^[33]) w)
    (early : avoids ((collatzStep^[33]) w) 33 w=true)
    (late : avoids ((collatzStep^[33]) w) (j+1) z=true)
    (different : (collatzStep^[32]) w≠(collatzStep^[j]) z) : fresh w z 33 (j+1) := by
  have point := ClockGap.corner (f:=collatzStep) (i:=32) (j:=j)
    (show (collatzStep^[33]) w=(collatzStep^[33]) w from rfl) hit
    (fun a le => misses early a (by omega)) (fun b le => misses late b (by omega)) different
  exact ⟨hit.symm,fun a lt b le eq => lt.ne ((point a lt.le b le).mp eq).1⟩

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

theorem display :
    x%2^64=131071 ∧ y%2^64=131071 ∧ x%3=1 ∧ y%3=2 ∧
    p%3≠0 ∧ q%3≠0 ∧ oddMoves p 113=48 ∧ oddMoves q 123=52 := by decide +kernel

theorem first_pair : fresh x p 33 113 :=
  join (j:=112) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem second_pair : fresh y q 33 123 :=
  join (j:=122) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem exact_costs : ExactAt false 17 x 48 ∧ ExactAt false 17 y 52 := by
  refine ⟨⟨⟨by decide,by decide +kernel,p,113,by decide +kernel,by simp,
    first_pair,by decide +kernel⟩,?_⟩,⟨⟨by decide,by decide +kernel,q,123,by decide +kernel,
    by simp,second_pair,by decide +kernel⟩,?_⟩⟩
  · exact fun k h => (one_trit_prices k).1.mp (h.retain (by decide +kernel))
  · exact fun k h => (one_trit_prices k).2.2.1.mp (h.retain (by decide +kernel))

theorem both_removed : ¬LeastUnitFailure x ∧ ¬LeastUnitFailure y :=
  ⟨fun h => h.no_meeting (x:=p) (by decide +kernel) (by decide +kernel) ⟨33,113,first_pair.1⟩,
   fun h => h.no_meeting (x:=q) (by decide +kernel) (by decide +kernel) ⟨33,123,second_pair.1⟩⟩

#print axioms exact_costs
#print axioms both_removed
#print axioms all_rises
#print axioms transfer_price
#print axioms unbounded_margin
#print axioms dearer
#print axioms split17

end RiseClient
