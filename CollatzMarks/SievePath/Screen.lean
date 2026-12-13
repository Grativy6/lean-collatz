import CollatzMarks.SievePath.Overlap

/-! The sharper test still leaves a child of every parent.
Here and only here the new clock proof supplements the prefix
test at address 236201, after its 33rd additional bit. -/
namespace CollatzMarks.SievePath
open Finset Thin
open private earlier from CollatzMarks.Thin
variable {a d t : ℕ}

def screen (a d : ℕ) :=
  if a=236201 ∧ 33≤d then rest d else survivors a d

theorem miss (init : (start a t)%3≠0) (out : t%2^d∉screen a d) :
    Resolved (start a t) := by
  unfold screen at out
  split at out
  · next h =>
    obtain ⟨rfl,deep⟩ := h
    exact rest_out deep out
  exact SievePath.out init out

theorem has_child (cand : Refined.Candidate a) (d : ℕ) :
    (screen a d).Nonempty := by
  unfold screen
  split
  · next h =>
    obtain ⟨rfl,deep⟩ := h
    obtain ⟨k,small,price⟩ := rising_child 236201 d
    have live := survives_rise cand price
    have ne : k%2^33≠key := by
      intro eq
      have jump := earlier deep _ _ price
      rw [←score_period,eq] at jump
      exact (by decide +kernel : score 236201 33 key<33).not_ge jump
    exact ⟨k,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr small,live⟩,ne⟩⟩
  exact every_parent cand _

theorem checkpoint_iff : CollatzTarget ↔
    ∀ a<4478976, ∀ t, Refined.Candidate (start a t) →
      ∃ d, t%2^d∉screen a d := by
  constructor
  · intro all a bound t cand
    obtain ⟨d,bad⟩ := all_prefixes.mp all a bound t cand
    have no : t%2^d∉survivors a d :=
      fun h => bad ((periodic _ _ _).mp (mem_filter.mp h).2)
    refine ⟨d,?_⟩
    unfold screen
    split
    · next h =>
      obtain ⟨rfl,_⟩ := h
      exact fun mem => no (mem_filter.mp mem).1
    exact no
  intro go
  apply conclude
  intro a low k hc init
  obtain ⟨_,no⟩ := go a low k hc
  exact miss init no

end CollatzMarks.SievePath
