import CollatzMarks.LocalFloor.Grid

/-! Keep the same endpoint test, including the old clock
exception at 236201, only on the parents which remain. -/
namespace CollatzMarks.LocalFloor
open Thin SievePath
variable {x y a t : ℕ}

theorem fixed (a t : ℕ) : key (start a t)=key a := by
  have h (b : ℕ) (dv : b∣4478976) : start a t ≡ a [MOD b] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left dv _)
  exact Prod.ext (h 2048 (by decide)) (h 2187 (by decide))

theorem unique (a : ℕ) (small : a<4478976) (b : ℕ) (sm : b<4478976) : key a=key b ↔ a=b := by
  constructor
  · intro eq
    have use : a ≡ b [MOD 2048 * 2187] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2048 2187)).mp
        ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    exact use.eq_of_lt_of_lt small sm
  rintro rfl; rfl

theorem rows_removed (n : ℕ) :
    covered n ↔ n%4478976 ∈ [680153,1502465,1632593,4249337] := by
  let a := n%4478976
  have eq := fixed a (n/4478976)
  rw [show start a (n/4478976)=n from Nat.mod_add_div ..] at eq
  have low : a<4478976 := Nat.mod_lt _ (by decide)
  rw [←removed,eq,show deleted={key 680153,key 1502465,key 1632593,key 4249337} by decide]
  simp only [Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false,
    unique a low 680153 (by decide),unique a low 1502465 (by decide),unique a low 1632593 (by decide),
    unique a low 4249337 (by decide)]
  rfl

theorem residual : CollatzTarget ↔
    ∀ a<4478976, key a∈live → ∀ t, ∃ d, t%2^d∉screen a d := by
  constructor
  · intro all a le old t
    have keep : key (start a t)∈live := by rw [fixed];exact old
    exact checkpoint_iff.mp all a le t ((read _).mp keep).1
  intro test
  apply conclude
  intro a le t cand unit
  by_cases got : covered (start a t)
  · exact .inr (smaller got)
  have keep := (read _).mpr ⟨cand,got⟩
  rw [fixed] at keep
  obtain ⟨d,drop⟩ := test a le keep t
  exact miss unit drop

theorem old_home : key 236201∈live :=
  (read 236201).mpr ⟨Refined.candidate_at_236201 (by decide),by decide⟩

theorem all_still_live (h : key a∈live) (d : ℕ) : (screen a d).Nonempty :=
  has_child ((read _).mp h).1 d

end CollatzMarks.LocalFloor
