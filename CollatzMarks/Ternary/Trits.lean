import CollatzMarks.Ternary.Rows
import CollatzMarks.Guards.Long

/-! Replace the original ten residues modulo 27 by a test on eight
ternary digits. Reject only a direct hit from a smaller unit. -/
namespace CollatzMarks.TernaryPrice
open Finset

/-- Membership in this table decides whether at least one of the new
first prices beyond the original unit filter applies. -/
def extra (n : ℕ) : Bool :=
  decide (n%243 ∈ fresh 4) || decide (n%2187 ∈ fresh 6) || decide (n%6561 ∈ fresh 7)

private theorem add_row (n r : ℕ) :
    accepts n (r+1)=true ↔ accepts n r=true ∨ n%3^(r+2) ∈ fresh (r+1) := by
  rw [fresh_iff (by omega : 0<r+1),Nat.add_sub_cancel]
  cases h : accepts n r
  · simp
  · have := h
    rw [accepts,h]
    simp

theorem unchanged (n : ℕ) :
    accepts n 8=true ↔ accepts n 2=true ∨ extra n=true := by
  have each (r : ℕ) := add_row n r
  rw [each 7,each 6,each 5,each 4,each 3,each 2,at3,at5,at8,extra,
    Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  simp only [List.not_mem_nil,or_false,or_assoc]
  rfl

private theorem old_no {n : ℕ} (h : n%27 ∈ Guards.ternary) : accepts n 2=false := by
  obtain ⟨a,b⟩ := (Guards.ternary_iff n).mp h
  rw [Bool.eq_false_iff,ne_eq,add_row n 1,add_row n 0,at1,at2]
  simp [accepts]
  omega

theorem extra_iff {n : ℕ} (odd : n%2=1) (big : 4478976≤n)
    (h : n%27 ∈ Guards.ternary) :
    extra n=true ↔ Direct n 8 := by
  have decide8 := decide_direct odd big gap_small (by decide : 8≤7620)
  rw [accepts_congr (Nat.mod_modEq n _),unchanged,old_no h] at decide8
  simpa using decide8

theorem no_extra {n : ℕ} (fail : LeastUnitFailure n) : extra n=false := by
  have h := excludes_failure (K:=8) fail
  rw [accepts_congr (Nat.mod_modEq n _),Bool.eq_false_iff,ne_eq,unchanged] at h
  exact Bool.eq_false_iff.mpr fun hit ↦ h (.inr hit)

theorem extra_mod (n : ℕ) : extra (n%6561)=extra n := by
  rw [extra,extra,Nat.mod_mod_of_dvd _ (by decide : 243∣6561),
      Nat.mod_mod_of_dvd _ (by decide : 2187∣6561),Nat.mod_mod]

def kept := (range 6561).filter (fun x ↦ x%27 ∈ Guards.ternary ∧ extra x=false)
def addresses (d : ℕ) := Guards.accepted 8 d ×ˢ kept

theorem codes_iff {n d : ℕ} :
    (n%2^d,n%6561) ∈ addresses d ↔
      (n%2^d,n%27) ∈ Guards.codes d ∧ extra n=false := by
  rw [addresses,mem_product,kept,mem_filter,mem_range,Guards.codes,mem_product,
    Nat.mod_mod_of_dvd n (by decide : 27∣6561),extra_mod]
  have lt := Nat.mod_lt n (show 0<6561 by decide)
  simp only [lt,true_and,and_assoc]

theorem equivalent (d : ℕ) :
    CollatzTarget ↔ ∀ n : ℕ, 4478976<n →
      (n%2^d,n%6561) ∈ addresses d → RunPair.Settled n := by
  constructor
  · intro all n big _
    exact .inl (all _ (by omega))
  intro tests
  apply LeastUnitFailure.iff_none.mpr
  intro n fail
  have old : (n%2^d,n%27) ∈ Guards.codes d := by
    refine mem_product.mpr ⟨Guards.accepted_iff.mpr (Guards.unconditional fail d),?_⟩
    apply (Guards.ternary_iff n).mpr
    exact ⟨by have := fail.phases;omega,fun h ↦ (RunPair.surviving_parent fail h).1⟩
  rcases tests n (fail.above CollatzMarks.Cycle.checked_floor)
      (codes_iff.mpr ⟨old,no_extra fail⟩) with good|⟨p,small,unit,meet⟩
  · exact fail.bad good
  · exact fail.no_meeting small unit meet

theorem six {n : ℕ} (odd : n%2=1) (large : 4478976≤n) (low : n%729=433) :
    (Least n 6 ↔ n%2187≠433) ∧ (n%2187=433 → ¬ Direct n 8) := by
  constructor
  · rw [price_iff odd large gap_small (by decide : 0<6) (by decide),at6]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  intro rem
  have test := decide_direct odd large gap_small (by decide : 8≤7620)
  rw [accepts_congr (Nat.mod_modEq n _),unchanged] at test
  have tern : n%27 ∈ Guards.ternary := by rw [show n%27=1 by omega];decide
  have cases : n%6561=433 ∨ n%6561=2620 ∨ n%6561=4807 := by omega
  have reject : extra n=false := by
    rw [←extra_mod n]
    rcases cases with a|a|a <;> rw [a,extra,at4,at6,at7] <;> decide
  rw [old_no tern,reject] at test
  exact fun h ↦ (by decide : ¬(false=true ∨ false=true)) (test.mpr h)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem count_kept : kept.card=2330 := by
  unfold kept extra
  simp only [at4,at6,at7]
  decide +kernel

theorem rate : 138902*(addresses 148).card < 2^148*6561 := by
  rw [addresses,card_product,Guards.large_count,count_kept]
  decide

end CollatzMarks.TernaryPrice
