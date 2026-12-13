import CollatzMarks.Second.Widths

/-! At surplus at most thirteen, only three combinations of the
positive and negative paths fit. A small finite test sees them all. -/
namespace CollatzMarks.Second
open Mirror
variable {r s a B b c w d : ℕ}

def Listed (r s b c a B w : ℕ) : Prop :=
  s=2 ∧ b=3 ∧ a=15 ∧ B=1 ∧
    ((r=2 ∧ c=2 ∧ w=1) ∨ (r=2 ∧ c=3 ∧ w=3) ∨ (r=3 ∧ c=3 ∧ w=1))

instance : Decidable (Listed r s b c a B w) := by unfold Listed;infer_instance

private def accepts (s b a : ℕ) : Bool :=
  (List.range (7-b)).all fun c =>
    (List.range 10).all fun i =>
      let r := i+2
      (List.range (2^(b+c+1))).all fun w =>
        let B := 2^(b+1)-a
        (w%2 != 1) || (shortcutProfile (r+c) w != (r,B)) || decide (Listed r s b c a B w)

private def classify (s : ℕ) :=
  (List.range 7).all fun b => (List.range (2^(b+1))).all fun a =>
    !decide (Seed s (s+b) a) || accepts s b a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem verdict : classify 2=true ∧ classify 3=true ∧ classify 4=true := by
  decide +kernel

theorem Shape.listed (ok : Shape r s b c a B w) (lo : 2≤r) (live : 2≤s)
    (pay : Pays d b c) (cap : d≤13) : Listed r s b c a B w := by
  have hi := ok.short (by omega) pay cap
  have small := small_width pay cap
  have upper := ok.first_bound pay
  have bound := ok.below
  have claims : classify s=true := by
    interval_cases s
    · exact verdict.1
    · exact verdict.2.1
    · exact verdict.2.2
  obtain ⟨seed,pos,total,_,odd,go⟩ := ok
  have row := List.all_eq_true.mp claims b (List.mem_range.mpr (by omega))
  have entry := List.all_eq_true.mp row a (List.mem_range.mpr (by omega))
  simp only [decide_eq_true seed,Bool.not_true,Bool.false_or] at entry
  have choice := List.all_eq_true.mp entry c (List.mem_range.mpr (by omega))
  have ix := List.all_eq_true.mp choice (r-2) (List.mem_range.mpr (by omega))
  have check := List.all_eq_true.mp ix w (List.mem_range.mpr bound)
  simpa only [show 2^(b+1)-a=B by omega,Nat.sub_add_cancel lo,odd,go,
    bne_self_eq_false,Bool.false_or,decide_eq_true_eq] using check

theorem complete (ok : Listed r s b c a B w) : Shape r s b c a B w := by
  rcases ok with ⟨rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ <;>
    unfold Shape <;> decide +kernel

theorem threshold (ok : Listed r s b c a B w) : Pays d b c ↔
    11≤d ∧ (c=2 ∨ 12≤d) := by
  have hb := ok.2.1
  have hc : c=2 ∨ c=3 := by unfold Listed at ok;omega
  subst b
  constructor
  · intro fee
    have lo : 11≤d := by
      by_contra! bad
      have top := fee.raise (show d≤10 by omega)
      rcases hc with rfl|rfl <;> exact (by revert top;unfold Pays;decide)
    refine ⟨lo,?_⟩
    rcases hc with eq|rfl
    · exact .inl eq
    exact .inr (by by_contra! bad; exact (by unfold Pays;decide : ¬Pays 11 3 3) (fee.raise (by omega)))
  rintro ⟨lo,yes⟩
  rcases hc with rfl|rfl
  · exact Pays.raise (by unfold Pays;decide : Pays 11 3 2) lo
  exact Pays.raise (by unfold Pays;decide : Pays 12 3 3) (by omega)

end CollatzMarks.Second
