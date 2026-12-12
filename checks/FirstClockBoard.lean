import FirstAt55
import Fourth
import ThreeReadings
import Mathlib.Data.Fintype.Card

/-!
The five cases are attached to ordinary paths. An identifier belongs to the source
board. The old observation contains only the common address and three target answers.
-/

namespace CollatzMarks.Reverse.RoomA

def atTime (n i : ℕ) : Prop :=
  ∃ p < n, p%12 = 5 ∧ ∃ j, (collatzStep^[i]) n = (collatzStep^[j]) p

def firstAt (n i : ℕ) : Prop := atTime n i ∧ ∀ t < i, ¬ atTime n t

def costAnswer (n : ℕ) : Option ℕ → Prop
  | none => ¬ HasAncestor n
  | some d => Sample.minimumCost n d

structure Case where
  k : ℕ
  cost : Option ℕ
  time : ℕ

def casesOnBoard : Fin 5 → Case
  | 0 => ⟨0, none, 42⟩
  | 1 => ⟨1, none, 55⟩
  | 2 => ⟨3160, some 14, 0⟩
  | 3 => ⟨8992, some 15, 0⟩
  | 4 => ⟨645, some 16, 0⟩

private theorem zero_of_minimum {n d : ℕ} (h : Sample.minimumCost n d) : firstAt n 0 := by
  obtain ⟨p, small, marked, j, eq, _⟩ := h.1
  exact ⟨⟨p,small,marked,j,eq.symm⟩, by intro t lt; omega⟩

private theorem minimum_at_zero : firstAt (home 0) 42 := by
  obtain ⟨early, a, b, small, mark⟩ := first_possible_meeting
  refine ⟨⟨8417,small,mark,1,a.trans b.symm⟩, ?_⟩
  rintro t ht ⟨p, hp, hm, j, hj⟩
  exact early t ht p hp hm j hj

private theorem minimum_at_one : firstAt (home 1) 55 := by
  obtain ⟨early, eq, small, mark⟩ := first_meeting_one
  refine ⟨⟨2870945,small,mark,0,eq⟩, ?_⟩
  rintro t ht ⟨p, hp, hm, j, hj⟩
  exact early t ht p hp hm j hj

theorem answers (i : Fin 5) :
    let row := casesOnBoard i
    let n := home row.k
    n%4478976 = 236201 ∧ Sample.meeting n ∧
      (HasAncestor n ↔ row.cost.isSome = true) ∧ costAnswer n row.cost ∧ firstAt n row.time := by
  intro row n
  have h : costAnswer n row.cost ∧ firstAt n row.time := by
    dsimp only [n,row]
    fin_cases i
    · exact ⟨no_ancestor_zero, minimum_at_zero⟩
    · exact ⟨no_ancestor_one, minimum_at_one⟩
    · exact ⟨Sample.second, zero_of_minimum Sample.second⟩
    · exact ⟨Sample.third, zero_of_minimum Sample.third⟩
    · exact ⟨fourth_minimum, zero_of_minimum (n:=home 645) (d:=16) fourth_minimum⟩
  obtain ⟨p, hp, hm, j, hj⟩ := h.2.1
  refine ⟨Sample.same_address row.k, ⟨p,hp,hm,row.time,j,hj⟩, ?_, h⟩
  have c := h.1
  cases eq : row.cost with
  | none =>
    rw [eq] at c
    exact ⟨fun hh ↦ False.elim (c hh), by simp⟩
  | some d =>
    rw [eq] at c
    obtain ⟨q, hq, mq, t, ht, _⟩ := (show Sample.minimumCost n d from c).1
    exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨q,hq,mq,t,ht⟩⟩

/-- The old three answers and address do not determine the first forward time. -/
def observed (i : Fin 5) : ℕ × Bool × Bool × Option ℕ :=
  let e := casesOnBoard i
  (home e.k % 4478976, true, e.cost.isSome, e.cost)

theorem no_decoder : ¬ ∃ decode : ℕ × Bool × Bool × Option ℕ → ℕ,
    ∀ i, firstAt (home (casesOnBoard i).k) (decode (observed i)) := by
  rintro ⟨decode,correct⟩
  have a : firstAt (home 0) (decode (observed 0)) := correct 0
  have b : firstAt (home 1) (decode (observed 0)) := by
    rw [show observed 0 = observed 1 from rfl]
    exact correct 1
  by_cases early : decode (observed 0) < 55
  · exact minimum_at_one.2 _ early b.1
  · exact a.2 42 (by omega) minimum_at_zero.1

def decodeTime (cost : Option ℕ) (extra : Bool) : ℕ :=
  if cost.isSome then 0 else if extra then 55 else 42

theorem one_bit_suffices (i : Fin 5) :
    firstAt (home (casesOnBoard i).k) (decodeTime (casesOnBoard i).cost (decide (i = 1))) := by
  have he : ∀ t : Fin 5, decodeTime (casesOnBoard t).cost (decide (t = 1)) =
      (casesOnBoard t).time := by decide
  rw [he i]
  exact (answers i).2.2.2.2

/-- The old four labels are occupied. A joint code gives the new case label four. -/
def jointLabel : Fin 5 → Fin 5
  | 0 => 3
  | 1 => 4
  | 2 => 0
  | 3 => 1
  | 4 => 2

def jointAnswer (i : Fin 5) := ((casesOnBoard i).cost, (casesOnBoard i).time)

/-- Five distinct pairs require a fifth label, even though either question alone fits in two bits. -/
theorem joint_cost_exact :
    (∀ i j, jointLabel i = jointLabel j → jointAnswer i = jointAnswer j) ∧
    ¬ ∃ code : Fin 5 → Fin 4, ∀ i j, code i = code j → jointAnswer i = jointAnswer j := by
  refine ⟨by decide, ?_⟩
  rintro ⟨code,h⟩
  have distinct : ∀ i j, jointAnswer i = jointAnswer j → i = j := by decide
  have inj : Function.Injective code := fun i j hcode ↦ distinct i j (h i j hcode)
  have bound := Fintype.card_le_of_injective code inj
  simp at bound

/-- Source identifiers and claims to be passed to the finite receipt reader. -/
def exportRow (i : Fin 5) : String :=
  let e := casesOnBoard i
  let d := e.cost.elim "none" toString
  let direct := if e.cost.isSome then "yes" else "no"
  s!"{home e.k} {home e.k % 4478976} yes {direct} {d} {e.time} {(jointLabel i).val}"

#eval (List.finRange 5).map exportRow
#print axioms answers
#print axioms no_decoder
#print axioms one_bit_suffices
#print axioms joint_cost_exact

end CollatzMarks.Reverse.RoomA
