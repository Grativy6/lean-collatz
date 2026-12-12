import CollatzMarks.UnitMinimum
import CollatzMarks.FirstMeeting
import Mathlib.Tactic.FinCases

/-! Three different clocks at the same starting value. The comparison
below only changes which smaller companions qualify. -/

namespace CollatzMarks.RunPair

private def avoids (bound : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | f+1,x =>
    if x == 354302 then false
    else if x < bound || x == 1 then true
    else avoids bound f (if x%2=0 then x/2 else (3*x+1)/2)

private theorem safe {b f x : ℕ} (unit : x%3≠0)
    (lower : ∀ p < b, p%3≠0 → ∀ j, (collatzStep^[j]) p≠354302)
    (check : avoids b f x=true) :
    ∀ j, (collatzStep^[j]) x≠354302 := by
  induction f generalizing x with
  | zero => simp [avoids] at check
  | succ f ih =>
    simp only [avoids,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq] at check
    split at check
    · contradiction
    next ne =>
      split at check
      next stop =>
        rcases stop with small|rfl
        · exact lower _ small unit
        · exact Reverse.loop_avoids (by decide)
      next =>
        intro j
        cases j with
        | zero => exact ne
        | succ i =>
          rw [Function.iterate_succ_apply]
          by_cases even : x%2=0
          · rw [show collatzStep x=x/2 by simp [collatzStep,Nat.even_iff,even]]
            rw [if_pos even] at check
            exact ih (by omega) check _
          · rw [show collatzStep x=3*x+1 by simp [collatzStep,Nat.even_iff,even]]
            rw [if_neg even] at check
            cases i with
            | zero => change 3*x+1≠354302;omega
            | succ j =>
              rw [Function.iterate_succ_apply,show collatzStep (3*x+1)=(3*x+1)/2 by
                simp [collatzStep,Nat.even_iff,show (3*x+1)%2=0 by omega]]
              exact ih (by omega) check _

private theorem fast {p : ℕ} (lt : p<236201) (un : p%3≠0) (easy : p%4≠3) :
    avoids p 3 p=true := by
  by_cases e : p%2=0
  · rw [avoids,if_neg (by simp;omega)]
    split
    · rfl
    · rw [avoids,if_neg (by simp;omega),if_pos (by simp;omega)]
  · rw [avoids,if_neg (by simp;omega)]
    split
    · rfl
    next no =>
      simp at no
      rw [avoids,if_neg (by simp;omega)]
      split
      · rfl
      · rw [if_pos (by omega),avoids,if_neg (by simp;omega),if_pos (by simp;omega)]

private def row (i : ℕ) : Bool :=
  (List.range 243).all fun j =>
    let a := 12*(243*i+j)
    avoids (a+7) 130 (a+7) && avoids (a+11) 130 (a+11)

private theorem smaller (rows : ∀ i : Fin 81, row i.val=true)
    (p : ℕ) (lt : p<236201) (un : p%3≠0) :
    ∀ j, (collatzStep^[j]) p≠354302 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have lower : ∀ q < p, q%3≠0 → ∀ j, (collatzStep^[j]) q≠354302 :=
      fun q h => ih q h (h.trans lt)
    by_cases easy : p%4≠3
    · exact safe un lower (fast lt un easy)
    let k := p/12
    have rem : p=12*k+7 ∨ p=12*k+11 := by unfold k;omega
    have bound : k<19683 := by omega
    have a : row (k/243)=true := rows ⟨k/243,by omega⟩
    have b := List.all_eq_true.mp a (k%243) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    dsimp only at b
    rw [Bool.and_eq_true] at b
    have parts : 243*(k/243)+(k%243)=k := by omega
    rw [parts] at b
    rcases rem with eq|eq
    · have test := b.1
      rw [←eq] at test
      exact safe un lower test
    · have test := b.2
      rw [←eq] at test
      exact safe un lower test

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem rows (i : Fin 81) : row i.val=true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

/-- Time on the original path is minimized. The companion clock
is unbounded. Requiring a unit moves the optimum from zero to three. -/
theorem first_unit :
    (∀ i < 3, ∀ p < 236201, p%3≠0 → ∀ j : ℕ,
      (collatzStep^[i]) 236201 ≠ (collatzStep^[j]) p) ∧
    (collatzStep^[3]) 236201=177151 ∧ 177151 < 236201 ∧ 177151%3≠0 := by
  refine ⟨?_,by decide +kernel⟩
  intro i hi p small un j eq
  apply smaller rows p small un (2-i+j)
  rw [Function.iterate_add_apply,←eq,←Function.iterate_add_apply,show 2-i+i=2 by omega]
  decide +kernel

def By (admitCompanion : ℕ → Prop) (d : ℕ) : Prop :=
  ∃ i ≤ d, ∃ p < 236201, admitCompanion p ∧ ∃ j : ℕ,
    (collatzStep^[i]) 236201 = (collatzStep^[j]) p

/-- Same starting value and same deadline convention. Changing only
the companion rule gives three distinct answers. -/
theorem three_clocks (d : ℕ) :
    By (fun p => 0<p) d ∧
    (By (fun p => p%3≠0) d ↔ 3≤d) ∧
    (By (fun p => p%12=5) d ↔ 42≤d) := by
  obtain ⟨neg,a,u,v⟩ := first_unit
  obtain ⟨neg',b,c,r,s⟩ := Reverse.first_possible_meeting
  refine ⟨⟨0,Nat.zero_le _,157467,by decide,by decide,2,by decide⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨i,le,p,lt,unit,j,e⟩
    exact le_of_not_gt fun early => neg i (le.trans_lt early) p lt unit j e
  · exact fun le => ⟨3,le,177151,u,v,0,a⟩
  · rintro ⟨i,le,p,lt,rem,j,e⟩
    exact le_of_not_gt fun early => neg' i (le.trans_lt early) p lt rem j e
  · exact fun le => ⟨42,le,8417,r,s,1,b.trans c.symm⟩

/-- The odd-run formula also gives a later meeting before step 42.
That witness fails the checkpoint test. -/
theorem later_at_home :
    partner 177151=132863 ∧ (collatzStep^[24]) 236201=5107738 ∧
    (collatzStep^[18]) 132863=5107738 ∧ 132863%12≠5 := by decide +kernel

end CollatzMarks.RunPair
