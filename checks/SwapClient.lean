import CollatzMarks

/-! An ordinary-clock consumer of the decoded pair. The same old
remainder 11076 is compatible with all three size comparisons. -/

namespace CollatzMarks.TradeDemo
open Origin Roll Trade

def daylight (q : ℕ) : Bool × Bool :=
  let w := 9*(q/64)
  (decide (right w < Exit.start q), decide (2*w+1 < Exit.start q))

theorem three_inputs :
    decode 7641924 = some (4770815,8) ∧
    decode 47952708 = some (19957759,9) ∧
    decode 27797316 = some (7712767,10) ∧
    daylight 7641924=(true,true) ∧ daylight 47952708=(false,true) ∧
    daylight 27797316=(false,false) ∧
    7641924%41472=11076 ∧ 47952708%41472=11076 ∧ 27797316%41472=11076 := by
  decide +kernel

theorem traces :
    Trace 4770815 7641924 8 0 3 63 1074645 ∧
    Trace 19957759 47952708 9 0 3 63 6743349 ∧
    Trace 7712767 27797316 10 0 3 63 3908997 := by
  refine ⟨?_,?_,?_⟩
  · exact first_trace (a:=477620) (u:=12895749)
      ((exact_source _ _ _).mp three_inputs.1) (by decide) (by decide) (by decide)
  · exact first_trace (a:=2997044) (u:=80920197)
      ((exact_source _ _ _).mp three_inputs.2.1) (by decide) (by decide) (by decide)
  · exact first_trace (a:=1737332) (u:=46907973)
      ((exact_source _ _ _).mp three_inputs.2.2.1) (by decide) (by decide) (by decide)

theorem row_twelve : RunPair.Settled 19957759 :=
  rescue traces.2.1 (by decide) (swap_eight 749261) (by decide)

/-- With the original clock stopped at 31 the numerical value is
still too large. A smaller parent gets there in just two steps. -/
theorem witness :
    (collatzStep^[31]) 19957759=20230049 ∧
    (collatzStep^[2]) 13486699=20230049 ∧
    13486699<19957759 ∧ 19957759<20230049 ∧ 13486699%3≠0 ∧
    (∀ i : Fin 32, 19957759 ≤ (collatzStep^[i.val]) 19957759) := by decide +kernel

/-- Both returned candidates at cost thirteen exceed the starting
number. Six further ordinary steps suffice here. -/
theorem beyond :
    (collatzStep^[33]) 7712767=11726993 ∧
    (collatzStep^[2]) 7817995=11726993 ∧ 7712767<7817995 ∧
    (collatzStep^[39]) 7712767=6596434 ∧ 6596434<7712767 := by decide +kernel

def pick (i : Fin 3) : ℕ := if i.val=0 then 7641924 else if i.val=1 then 47952708 else 27797316

theorem receipt (i : Fin 3) : pick i%41472=11076 ∧ PairGate.active (pick i) := by
  fin_cases i <;> decide +kernel

theorem no_binary {code : Fin 3 → Fin 2} (read : ℕ → Fin 2 → Bool × Bool)
    (all : ∀ i, read (pick i%41472) (code i) = daylight (pick i)) : False := by
  have inj : Function.Injective code := by
    intro i j eq
    have e := all i
    rw [(receipt i).1,eq,←(receipt j).1,all] at e
    fin_cases i <;> fin_cases j <;> first | rfl | exact (absurd e (by decide +kernel))
  have h := Fintype.card_le_of_injective code inj
  simp at h

theorem two_bits : ∃ code : Fin 3 → Fin 4, ∃ read : Fin 4 → Bool × Bool,
    ∀ i, read (code i)=daylight (pick i) := by
  refine ⟨Fin.castLE (by decide : 3≤4),fun j =>
    (decide (j.val=0),decide (j.val<2)),?_⟩
  intro i
  fin_cases i <;> decide +kernel

example : True := by
  fail_if_success have : CollatzTarget := Exit.fixed
  fail_if_success have : CollatzTarget := Exit.uniform 0 1
  fail_if_success have : CollatzTarget := Exit.decoder 8 4 3 0 .left
  trivial

#print axioms witness
#print axioms beyond
#print axioms row_twelve
#print axioms no_binary
#print axioms two_bits

end CollatzMarks.TradeDemo
