import CollatzMarks

/-! A receipt experiment at a fixed input. Index 0 admits all positives,
1 excludes multiples of three, 2 requires five modulo twelve. The raw
input, eligibility convention on size, and two-clock semantics are fixed. -/

namespace CollatzMarks.CompanionRules
open RunPair

def answer (r : Fin 3) (d : ℕ) :=
  By (fun p => if r.val=0 then 0<p else if r.val=1 then p%3≠0 else p%12=5) d

def earliest (r : Fin 3) : ℕ := if r.val=0 then 0 else if r.val=1 then 3 else 42

theorem chart (r : Fin 3) (d : ℕ) : answer r d ↔ earliest r≤d := by
  obtain ⟨a,b,c⟩ := three_clocks d
  fin_cases r
  · exact iff_of_true a (Nat.zero_le d)
  · exact b
  · exact c

def Reads {α : Type} (code : Fin 3 → α) :=
  ∃ decode : α → ℕ → Prop, ∀ r d, decode (code r) d ↔ answer r d

/-- The reader is given the deadline at query time. A single code
works at every deadline iff it preserves the three possible rules. -/
theorem universal {α : Type} (code : Fin 3 → α) :
    Reads code ↔ Function.Injective code := by
  constructor
  · rintro ⟨read,sound⟩ a b same
    have eq (d : ℕ) : earliest a≤d ↔ earliest b≤d := by
      rw [←chart,←chart,←sound,←sound,same]
    have ha := (eq (earliest a)).mp le_rfl
    have hb := (eq (earliest b)).mpr le_rfl
    fin_cases a <;> fin_cases b <;> simp [earliest] at ha hb ⊢
  · intro inj
    refine ⟨fun tag d => ∃ r, code r=tag ∧ earliest r≤d,?_⟩
    intro r d
    rw [chart]
    exact ⟨fun ⟨s,h,e⟩ => (inj h) ▸ e,fun h => ⟨r,rfl,h⟩⟩

theorem one_bit_fails (code : Fin 3 → Fin 2) : ¬ Reads code := by
  intro good
  have h := Fintype.card_le_of_injective code ((universal code).mp good)
  simp at h

theorem two_bits : ∃ code : Fin 3 → Fin 4, Reads code :=
  ⟨Fin.castLE (by decide : 3≤4), (universal _).mpr
    (fun _ _ eq => Fin.ext (congrArg (fun v : Fin 4 => v.val) eq))⟩

/-- Given a fixed earlier deadline, one bit is sufficient and necessary.
At the last threshold the answer is independent of the rule. -/
theorem single_query (d : ℕ) :
    (∃ tag : Fin 3 → Bool, ∀ r, tag r=true ↔ answer r d) ∧
    ((∀ a b, answer a d ↔ answer b d) ↔ 42≤d) := by
  refine ⟨⟨fun r => decide (earliest r≤d),fun r => by rw [chart];simp⟩,?_⟩
  constructor
  · intro same
    exact (chart 2 d).mp ((same 0 2).mp (by rw [chart];exact Nat.zero_le d))
  · intro le a b
    have all (r : Fin 3) : earliest r≤d := by unfold earliest;split_ifs <;> omega
    rw [chart,chart]
    exact iff_of_true (all a) (all b)

example : True := by
  fail_if_success have : CollatzTarget := RunPair.collatz_iff_transfer
  fail_if_success have : By (fun p => p%12=5) 3 := (three_clocks 3).2.1.mpr le_rfl
  trivial

#print axioms universal
#print axioms one_bit_fails
#print axioms two_bits
#print axioms single_query

end CollatzMarks.CompanionRules
