import CollatzMarks.Side.Price

/-! At eleven repeats even the *first* possible meeting has a
budget threshold. Five extra odd updates fail. A partner with
six reaches the meeting in 62 ordinary steps. -/
namespace CollatzMarks.Side
open Entrance Reverse Thin Route
variable {j t k p d h : ℕ}

theorem cheaper (lt : p<home (family j)) (mark : p%12=5) :
    ¬Seen p (home (family j)) 5 47 := by
  have s : selected 11 0 (family j) :=
    every_lift (t:=41382810645) (by unfold selected;decide +kernel) j
  have time := halved (by decide) s 5 8 (by decide)
  change (collatzStep^[47]) (home (family j))=_ ∧ oddMoves _ 47=19 at time
  rw [at_last,time.1,time.2]
  intro hit
  rcases back mark (by omega) hit with old|⟨y,_,_,eq,arr⟩
  · apply missed (by decide) s lt mark
    rw [at_last,(halved (by decide) s 4 16 (by decide)).1,(halved (by decide) s 4 16 (by decide)).2]
    rw [show 2*(8*base 11 (family j))=16*base 11 (family j) by ring] at old
    obtain ⟨b,yes,c⟩ := old
    exact ⟨b,yes,by omega⟩
  have same : y=oldGuest.value j := by
    rw [←(formulas j).2.1,guest];omega
  rw [same] at arr
  exact expensive lt mark arr

theorem available (j : ℕ) :
    alternate j<home (family j) ∧ alternate j%12=5 ∧
      Seen (alternate j) (home (family j)) 6 47 := by
  have s : selected 11 0 (family j) :=
    every_lift (t:=41382810645) (by unfold selected;decide +kernel) j
  have fee : oddMoves (home (family j)) 47=19 := (halved (by decide) s 5 8 (by decide)).2
  exact ⟨(formulas j).2.2.1,(formulas j).2.2.2,47,le_rfl,62,(replacement j).1.symm,
    by rw [fee,(replacement j).2]⟩

theorem budget_at_47 (s : selected 11 k t) :
    (∃ p<home t, p%12=5 ∧ Seen p (home t) d 47) ↔ 6≤d := by
  obtain ⟨j,rfl⟩ := selected_eleven s
  constructor
  · rintro ⟨p,lt,mark,i,hi,b,go,pay⟩
    by_contra! no
    exact cheaper lt mark ⟨i,hi,b,go,by omega⟩
  intro h
  obtain ⟨lt,mark,i,hi,b,go,pay⟩ := available j
  exact ⟨_,lt,mark,i,hi,b,go,by omega⟩

theorem at_eleven (s : selected 11 k t) (lo : 6≤d) (hi : d≤6+k) :
    (∃ p<home t, p%12=5 ∧ Seen p (home t) d h) ↔ 47≤h := by
  constructor
  · rintro ⟨p,lt,mark,i,le,b,go,pay⟩
    by_contra! no
    apply missed (by decide) s lt mark
    exact ⟨i,by omega,b,go,by omega⟩
  intro le
  obtain ⟨p,lt,mark,go⟩ := (budget_at_47 s).mpr lo
  exact ⟨p,lt,mark,go.extend le⟩

end CollatzMarks.Side
