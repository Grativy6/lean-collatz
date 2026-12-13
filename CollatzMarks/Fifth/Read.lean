import CollatzMarks.Fifth.Codes

/-! Determine the first fresh tick directly from two residues. -/
namespace CollatzMarks.Fifth
open MovingCut LocalFloor Across
variable {n : ℕ}

def code (n : ℕ) := n/12%531441

private theorem read5 (mark : n%12=5) (arm : n%32=29) :
    code n ∈ fifthCodes ↔ FifthTest n ∧ ¬By n 4 := by
  let q := n/12
  have rep : 5+12*q=n := by unfold q;omega
  have same : q%531441 ≡ q [MOD 3^12] := Nat.mod_mod ..
  have newer : extra5.read (q%531441)=extra5.read q := by
    simp only [extra5,Tree.both,period (by decide : 0+12=12) same]
  have first := new5 q
  rw [rep] at first
  have old := stop_iff q
  rw [rep,if_pos (by omega : n%8=5)] at old
  change q%531441 ∈ fifthCodes ↔ _
  rw [←table5,exact_difference,show (3:ℕ)^12=531441 by decide,and_iff_right (Nat.mod_lt _ (by decide : 0<531441)),
    newer,first,both_period same,Fourth.even_cut mark (by omega),or_iff_left (by omega : n%96≠77),
    ←old,Bool.not_eq_true]

private theorem read6 (mark : n%12=5) (arm : n%16=9) :
    code n ∈ sixthCodes ↔ SixthTest n ∧ ¬By n 5 := by
  let q := n/12
  have rep : 5+12*q=n := by unfold q;omega
  have same : q%531441 ≡ q [MOD 3^12] := Nat.mod_mod ..
  have newer : extra6.read (q%531441)=extra6.read q := by
    simp only [extra6,Tree.both,period (by decide : 0+12=12) same]
  have first := new6 q
  rw [rep] at first
  have old := Fourth.union_iff q (by omega)
  rw [rep] at old
  change q%531441 ∈ sixthCodes ↔ _
  rw [←table6,exact_difference,show (3:ℕ)^12=531441 by decide,and_iff_right (Nat.mod_lt _ (by decide : 0<531441)),
    newer,first,Fourth.periodic same,start1 mark (by omega),←old,Bool.not_eq_true]

private theorem small : ¬By 29 5 := by
  have no : ∀ p ∈ List.range 29, p%12=5 → ∀ j ∈ List.range 47, (collatzStep^[j]) p ≠ 34 := by
    decide +kernel
  rintro ⟨p,lt,m,yes⟩
  obtain ⟨j,hit,cost⟩ := Entrance.at_last.mp yes
  have bound := Reverse.clock_lt lt hit.symm
  rw [show Reverse.oddMoves 29 5=2 by decide] at cost
  exact no _ (List.mem_range.mpr lt) m j (List.mem_range.mpr (by omega))
    (hit.trans (by decide))

/-- Exact on every checkpoint, including the starts below the verified floor. -/
theorem full5 (mark : n%12=5) :
    By n 5 ∧ ¬By n 4 ↔ n%32=29 ∧ code n ∈ fifthCodes := by
  by_cases arm : n%32=29
  · by_cases low : n=29
    · subst n
      exact iff_of_false (fun y => small y.1) (fun z => (by decide : code 29 ∉ fifthCodes) z.2)
    rw [at13 mark (by omega) (by omega),read5 mark arm];tauto
  refine iff_of_false ?_ (fun h => arm h.1)
  rintro ⟨five,no⟩
  rcases (show n%8=1 ∨ n%16=5 ∨ n%96=77 by omega) with a|a|a
  · exact no ((start1 mark a).mp five)
  · exact no ((at5 mark a).mp five)
  exact no ((Fourth.even_cut mark (by omega)).mpr (.inr a))

theorem first5 (ok : key n ∈ live) :
    By n 5 ∧ ¬By n 4 ↔ n%128=125 ∧ code n ∈ fifthCodes := by
  have arms := rows ok
  unfold Shape at arms
  rw [full5 (marked ok)]
  exact and_congr (by omega) Iff.rfl

/-- This statement uses only the indicated low binary cases.
It does not require a surviving ternary label. -/
theorem shape6 (mark : n%12=5) (ok : Shape n) :
    By n 6 ∧ ¬By n 5 ↔ n%16=9 ∧ code n=182913 := by
  rw [sixth mark ok]
  by_cases arm : n%16=9
  · have h := read6 mark arm
    simp only [sixthCodes,List.mem_singleton] at h
    rw [h];tauto
  tauto

theorem first6 (ok : key n ∈ live) :
    By n 6 ∧ ¬By n 5 ↔ n%16=9 ∧ code n=182913 := shape6 (marked ok) (rows ok)

theorem single6 (mark : n%12=5) (ok : Shape n) :
    By n 6 ∧ ¬By n 5 ↔ n%25509168=14949545 := by
  rw [shape6 mark ok]
  have q : code n=182913 ↔ n%6377292=2194961 := by
    rw [show 6377292=12*531441 by decide,Nat.mod_mul,mark,code]
    omega
  rw [q,←Nat.mod_mod_of_dvd n (by decide : 16∣25509168),
    ←Nat.mod_mod_of_dvd n (by decide : 6377292∣25509168)]
  generalize h : n%25509168=y
  have small : y<25509168 := h ▸ Nat.mod_lt _ (by decide)
  clear * - small
  constructor
  · rintro ⟨a,b⟩
    have eq := Nat.mod_add_div y 6377292
    rw [b] at eq
    have cap : y/6377292 ≤ 3 :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide : 0<6377292)).mpr small)
    rw [←eq] at a ⊢
    generalize y/6377292 = z at cap a ⊢
    interval_cases z <;> first | rfl | exact False.elim ((by decide : ¬_) a)
  rintro rfl
  decide

end CollatzMarks.Fifth
