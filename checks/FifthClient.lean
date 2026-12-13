import CollatzMarks.Fifth.Earlier

/-! Check the new counts and a representative from each side of the
scope change without changing the public definition of Collatz. -/
namespace FifthClient
open CollatzMarks Across MovingCut LocalFloor

theorem totals :
    Fifth.gain5.card=135 ∧ Fifth.gain6.card=56 ∧
    Fifth.left5.card=30596026 ∧ Fifth.left6.card=30595970 :=
  ⟨Fifth.raw.1,Fifth.raw.2.1,Fifth.counts⟩

theorem question (n : ℕ) (ok : key n ∈ live) :
    (By n 6 ∧ ¬By n 5) ↔ n%25509168=14949545 :=
  Fifth.single6 (marked ok) (Fifth.rows ok)

theorem family (k : ℕ) :
    let n := 14949545 + 25509168*k
    By n 6 ∧ ¬By n 5 := by
  let n := 14949545+25509168*k
  have x : n%12=5 := by unfold n;omega
  have y : Fifth.Shape n := .inl (by unfold n;omega)
  exact (Fifth.single6 x y).mpr (by unfold n;omega)

theorem witnesses :
    key 4742141 ∈ live ∧ ¬By 4742141 4 ∧ By 4742141 5 ∧
    key 14949545 ∈ live ∧ ¬By 14949545 5 ∧ By 14949545 6 ∧
    (collatzStep^[5]) 4742141 = (collatzStep^[36]) 4678313 ∧
    (collatzStep^[6]) 14949545 = (collatzStep^[37]) 14748329 := by
  have a : key 4742141 ∈ live := (LocalFloor.read _).mpr
    (by unfold Refined.Candidate;decide +kernel)
  have b : key 14949545 ∈ live := (LocalFloor.read _).mpr
    (by unfold Refined.Candidate;decide +kernel)
  obtain ⟨h,i⟩ := (Fifth.first5 a).mpr (by decide +kernel)
  obtain ⟨j,k⟩ := (question _ b).mpr (by decide +kernel)
  exact ⟨a,i,h,b,k,j,by decide +kernel,by decide +kernel⟩

theorem before_filter :
    4742141%1594323=476661749%1594323 ∧ 4742141%8=476661749%8 ∧
    key 476661749 ∉ live ∧ ¬By 476661749 6 ∧ By 476661749 7 :=
  ⟨by decide,by decide,Fifth.filtered (by decide) (by decide) (by decide)⟩

/-- 29 lies outside the three binary cases. Its sixth value is the
smaller checkpoint 17, although it misses the displayed progression. -/
theorem exception :
    By 29 6 ∧ ¬By 29 5 ∧ 29%25509168≠14949545 := by
  have no : ¬By 29 4 := by
    intro old
    have sample : ∀ p ∈ List.range 29, p%12=5 → ∀ j ∈ List.range 44,
        (collatzStep^[j]) p ≠ 11 := by decide +kernel
    obtain ⟨p,lt,m,yes⟩ := old
    obtain ⟨j,e,fee⟩ := Entrance.at_last.mp yes
    have bound := Reverse.clock_lt lt e.symm
    rw [show Reverse.oddMoves 29 4=1 by decide] at fee
    exact sample p (List.mem_range.mpr lt) m j (List.mem_range.mpr (by omega)) (e.trans (by decide))
  refine ⟨⟨17,by decide,by decide,6,le_rfl,0,by decide,by decide⟩,?_,by decide⟩
  intro h
  exact (by decide : ¬(29%32=29 ∧ Fifth.code 29 ∈ Fifth.fifthCodes))
    ((Fifth.full5 (by decide)).mp ⟨h,no⟩)

theorem frontier : CollatzTarget ↔ ∀ a < 4478976, key a ∈ live →
    ∀ t, ∃ d, ¬Fifth.remains a d t := Fifth.coverage

#print axioms FifthClient.totals
#print axioms FifthClient.family
#print axioms FifthClient.witnesses
#print axioms FifthClient.before_filter
#print axioms FifthClient.exception
#print axioms FifthClient.frontier
#print axioms CollatzMarks.Fifth.last_modulus
end FifthClient
