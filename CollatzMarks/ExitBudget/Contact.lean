import CollatzMarks.ExitBudget.Prior

/-! The prices counted at step 33 answer an ordinary contact question
over the entire window with a relative budget. No freshness premise. -/

namespace CollatzMarks.ExitBudget
open Mirror Mirror.Seventeen Reverse
open private distinct from CollatzMarks.Mirror.Connect

theorem odd32 (j : ℕ) : oddMoves (source j) 32=16 := by
  have start : source j+1=2^16*(2*quotient j) := by rw [given];ring
  have stop : z j+1=3^16*(2*quotient j) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 16)
    rw [(shape j).2.1,start,Nat.mul_left_comm]
  exact (LongReturn.ones start stop).2

theorem odd33 (j : ℕ) : oddMoves (source j) 33=17 := by
  rw [show 33=32+1 by decide,oddMoves,odd32,(shape j).1,oddUpdate,
    if_neg (by have := (shape j).2.2;omega)]

theorem before {p i t j : ℕ} (small : p<source j) (early : i≤32)
    (hit : (collatzStep^[i]) (source j)=(collatzStep^[t]) p)
    (bill : oddMoves p t≤oddMoves (source j) i+37) : False := by
  obtain ⟨b,add⟩ := Nat.exists_eq_add_of_le early
  have go := (shape j).1
  have ct := odd32 j
  rw [add,Nat.add_comm,Function.iterate_add_apply,hit] at go
  rw [add,oddMoves_add,hit] at ct
  apply no_earlier (t:=t+b) small
  · rw [Nat.add_comm,Function.iterate_add_apply];exact go
  rw [oddMoves_add]
  omega

theorem fresh33 {p t j : ℕ} (small : p<source j)
    (hit : (collatzStep^[33]) (source j)=(collatzStep^[t]) p)
    (bill : oddMoves p t≤53) : fresh (source j) p 33 t := by
  have odd := (shape j).2.2
  have left : (collatzStep^[33]) (source j)=3*z j+1 := by
    rw [show 33=32+1 by decide,Function.iterate_succ_apply',(shape j).1,
      collatzStep,if_neg (by rw [Nat.even_iff];omega)]
  let y := 3*z j+1
  have size : source j<y-2*2^53 := by
    rw [line];unfold y z z0;norm_num;omega
  have high : 4<y := by omega
  have right : (collatzStep^[t]) p=y := hit.symm.trans left
  have bound : t≤159 := by
    apply Alternates.early right rfl
    have step := Nat.pow_le_pow_right (by decide : 0<2) bill
    have power := Nat.pow_le_pow_right (by decide : 0<6) bill
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (power.trans (by decide : 6^53≤2^(159+1))))
      (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))
  obtain _|i := t
  · rw [Function.iterate_zero_apply] at right;omega
  apply distinct (i:=32) left right _ high (.inl (by omega))
  rw [(shape j).1]
  intro eq
  rw [oddMoves] at bill
  exact no_earlier small eq.symm (by omega)

/-- Either a unit or a checkpoint, depending on the question. -/
def Contact (mark : Bool) (j : ℕ) : Prop :=
  ∃ p i t, p<source j ∧ p%3≠0 ∧ (mark=true → p%12=5) ∧ i≤33 ∧
    (collatzStep^[i]) (source j)=(collatzStep^[t]) p ∧
    oddMoves p t ≤ oddMoves (source j) i+36

theorem contact_iff (mark : Bool) (j : ℕ) :
    Contact mark j ↔ j%729 ∈ (if mark then At53.winners else At53.units) := by
  constructor
  · rintro ⟨p,i,t,small,unit,rule,le,hit,bill⟩
    have time : i=33 := by
      by_contra ne
      exact before small (by omega : i≤32) hit (by omega)
    subst i
    rw [odd33] at bill
    have first := fresh33 small hit bill
    cases mark
    · exact (At53.units_iff j).mp ⟨p,t,small,unit,first,bill⟩
    have div : 2^17∣source j+1 := ⟨quotient j,by rw [given,pow_zero,mul_one]⟩
    exact (At53.class_iff j).mp ⟨by decide,div,p,t,small,rule,first,bill⟩
  intro good
  cases mark
  · obtain ⟨p,t,small,unit,first,bill⟩ := (At53.units_iff j).mpr good
    exact ⟨p,33,t,small,unit,by simp,le_rfl,first.1,by rw [odd33];exact bill⟩
  obtain ⟨_,_,p,t,small,rule,first,bill⟩ := (At53.class_iff j).mpr good
  exact ⟨p,33,t,small,by have := rule rfl;omega,rule,le_rfl,first.1,by rw [odd33];exact bill⟩

end CollatzMarks.ExitBudget
