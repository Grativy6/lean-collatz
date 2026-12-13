import CollatzMarks.Side.Twins

/-! A deadline is measured on the original path. The smaller
checkpoint's own clock is unrestricted. The allowance applies
only to its excess odd updates at the meeting. -/
namespace CollatzMarks.Side
open Thin Entrance Reverse
variable {p h i d : ℕ}

def By (t d h : ℕ) := ∃ p<home t, p%12=5 ∧ Seen p (home t) d h

theorem always31 {k t : ℕ} (s : selected 3 k t) (le : 31≤h) : By t d h := by
  obtain ⟨mark,go⟩ := candidate le_rfl s
  refine ⟨_,(scales le_rfl s).mpr (by decide),mark,31,le,1,go.symm,?_⟩
  have bill : oddMoves (home t) 31=11 := (halved le_rfl s 5 8 (by decide)).2
  rw [bill]
  simp [oddMoves,oddUpdate,show guest 3 t%2≠0 by omega]
  omega

theorem light (le : d≤11) : By (left i) d h ↔ 31≤h := by
  obtain ⟨base,_,_,_,_,go,cost⟩ := data i
  constructor
  · rintro ⟨p,lt,mark,yes⟩
    by_contra! no
    have h30 := yes.extend (show h≤30 by omega)
    rw [at_last,go,cost] at h30
    obtain ⟨j,arrive,pay⟩ := h30
    rw [base] at lt
    exact priceTree_ok no_quick.1 lt mark ⟨j,arrive,by omega⟩
  exact always31 (near_branch i)

theorem twelve : By (left i) 12 h ↔ 3≤h := by
  obtain ⟨base,small,rem,go,cost,_⟩ := data i
  constructor
  · rintro ⟨p,lt,mark,yes⟩
    by_contra! no
    have h2 := yes.extend (show h≤2 by omega)
    rw [at_last,go,cost] at h2
    rw [base] at lt
    exact priceTree_ok no_quick.2 lt mark h2
  intro le
  obtain ⟨eq,a,b⟩ := rapid i
  exact ⟨quick i,small,rem,3,le,33,eq.symm,by rw [a,b]⟩

theorem other (le : d≤12) : By (right i) d h ↔ 31≤h := by
  have main : By (right i) 12 h ↔ 31≤h := first le_rfl (by decide) (far_branch i)
  constructor
  · rintro ⟨p,lo,rem,t,a,j,reach,pay⟩
    exact main.mp ⟨p,lo,rem,t,a,j,reach,by omega⟩
  exact always31 (far_branch i)

theorem earliest_partner {b : ℕ} (lt : p<home (family i)) (mark : p%12=5)
    (hit : (collatzStep^[b]) p=(collatzStep^[47]) (home (family i)))
    (pay : oddMoves p b≤25) : 62≤b := by
  have s : selected 11 0 (family i) :=
    every_lift (t:=41382810645) (by unfold selected;decide +kernel) i
  obtain ⟨step,_⟩ := halved (by decide) s 5 8 (by decide)
  change (collatzStep^[47]) (home (family i))=_ at step
  rw [step] at hit
  cases b with
  | zero => rw [Function.iterate_zero_apply] at hit;omega
  | succ b =>
    rw [Function.iterate_succ_apply',collatzStep] at hit
    rw [oddMoves] at pay
    split at hit
    · next even =>
      rw [Nat.even_iff] at even
      exfalso
      apply missed (by decide) s lt mark
      rw [at_last,(halved (by decide) s 4 16 (by decide)).1,(halved (by decide) s 4 16 (by decide)).2]
      exact ⟨b,by omega,by omega⟩
    by_contra! early
    apply at_most_sixty lt mark (b:=b) (by omega)
    rw [←(formulas i).2.1,guest];omega

end CollatzMarks.Side
