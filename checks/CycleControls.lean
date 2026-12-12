import CollatzMarks

/-! A downstream consumer. These examples separate actual returns,
possible score pairs and the open assumptions at the larger floor. -/
namespace CollatzMarks.Controls

open _root_.CollatzMarks.Cycle

/-- One fewer step of the same growth checker does not suffice. -/
theorem short_check_fails :
    ¬ Blocks.Pass 4478976 (3*(25*4478976)+17) (25*4478976) 21 := by
  unfold Blocks.Pass
  decide +kernel

/-- The count pair sits strictly inside the naive band at 2^71.
That fact alone supplies no corresponding orbit. -/
theorem bare_band :
    3^72057431991 < (2:ℕ)^114208327604 ∧
    2^114208327604*(2^71:ℕ)^72057431991 <
      (3*2^71+1:ℕ)^72057431991 := by
  have h (q p : ℕ) (ok : PowerCheck.test 3 1 q p false=true) :
      3^q < 2^p := by
    simpa only [one_pow,Nat.mul_one] using PowerCheck.upper (b:=1) (by decide) ok
  exact ⟨h _ _ (by decide +kernel),PowerCheck.lower (by decide) (by decide +kernel)⟩

/-- An explicit start admitted by the 68-step screen which drops later. -/
theorem admitted_then_drops :
    let x := 2361183241434822607903
    x ∈ potential ∧ (shortcut^[110]) x = 1517737779670061234621 ∧
      (shortcut^[110]) x < x := by
  dsimp only
  rw [potential_iff]
  exact ⟨⟨by decide,by decide,by decide,pass_iff.mp (by decide +kernel)⟩,
    by decide +kernel,by decide +kernel⟩

theorem next_parity :
    Carry.Same 11 3415 1367 ∧
    (shortcut^[11]) 3415%2=1 ∧ (shortcut^[11]) 1367%2=0 := by
  rw [Carry.same_iff]
  decide +kernel

/-- A decoder of the current low eleven bits cannot give the next
parity after those eleven transitions on both positions. -/
theorem no_twelve (f : ℕ → ℕ) :
    f (3415%2048) ≠ (shortcut^[11]) 3415%2 ∨
    f (1367%2048) ≠ (shortcut^[11]) 1367%2 := by
  rw [next_parity.2.1,next_parity.2.2,show 3415%2048=1367%2048 by decide]
  omega

theorem read_at_home (k : ℕ) :
    (∃ N, Carry.Machine (236201+4478976*k) N) ↔
      ∀ B, ∃ b ≥ B, 3^Thin.score 236201 (8*Thin.blocks b) (k%2^(8*Thin.blocks b)) ≤
        2^(203+32*b) := by
  have e (b : ℕ) : 11+8*Thin.blocks b=203+32*b := by unfold Thin.blocks;omega
  simpa only [Nat.one_mul,e,Thin.start] using Carry.finite_iff 236201 k (A:=1) le_rfl

#print axioms short_check_fails
#print axioms bare_band
#print axioms admitted_then_drops
#print axioms next_parity
#print axioms no_twelve
#print axioms read_at_home

end CollatzMarks.Controls
