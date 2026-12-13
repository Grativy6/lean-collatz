import CollatzMarks.Across.Opposite

/-! Intersect the direct test on the fixed input with the earlier
prefix and clock filters. The two readings use different moduli. -/
namespace CollatzMarks.Across
open LocalFloor Thin
variable {a d t : ℕ}

def stays (a d t : ℕ) :=
  label (start a t) ∈ remaining ∧
  start a (t%2^d) ∈ ClockGap.remainingCells d

theorem any_depth (low : a < 4478976) (ok : key a ∈ live) (d : ℕ) :
    ∃ k < 729*2^d, stays a d k := every_parent low ok d

theorem wins_early (small : a < 4478976) (ok : key a ∈ live)
    (out : ¬stays a d t) : Resolved (start a t) := by
  have mem : key (start a t) ∈ live := by rw [fixed]; exact ok
  by_cases now : Direct (start a t) 12
  · exact .inr (return_of_direct now)
  have before : start a (t%2^d) ∉ ClockGap.remainingCells d :=
    fun yes => out ⟨(keep _).mpr ⟨mem,now⟩,yes⟩
  rw [ClockGap.membership] at before
  by_cases hit : ClockGap.paid d (start a (t%2^d))
  · have same : start a (t%2^d)=start a t%period d := by
      have lo : start a (t%2^d)<period d := by
        have h := Nat.mul_le_mul_left 4478976 (Nat.mod_lt t (Nat.two_pow_pos d))
        change 4478976*(t%2^d+1)≤_ at h
        unfold start period; omega
      have eq : start a (t%2^d)+period d*(t/2^d)=start a t := by
        unfold start period
        rw [Nat.add_assoc,Nat.mul_assoc,←Nat.mul_add,Nat.mod_add_div]
      rw [←eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo]
    rw [same,ClockGap.paid_period] at hit
    obtain ⟨j,eq,h⟩ := ClockGap.paid_route hit
    rw [eq];exact .inr (ClockGap.wins h)
  have unit : (start a t)%3≠0 := by have := marked mem; omega
  exact escapes small ok unit (fun e => before ⟨e,hit⟩)

theorem coverage : CollatzTarget ↔ ∀ a < 4478976, key a ∈ live →
    ∀ t, ∃ d, ¬stays a d t := by
  constructor
  · intro all a low ok t
    obtain ⟨d,gone⟩ := ClockGap.coverage.mp all a low ok t
    exact ⟨d,fun h => gone h.2⟩
  intro exit_all
  apply SievePath.conclude
  intro a small t cand _
  by_cases old : covered (start a t)
  · exact .inr (LocalFloor.smaller old)
  have ok := (LocalFloor.read _).mpr ⟨cand,old⟩
  rw [fixed] at ok
  obtain ⟨d,no⟩ := exit_all a small ok t
  exact wins_early small ok no

end CollatzMarks.Across
