import CollatzMarks.Spare.Sound

/-! A new route need not change the answer. Five nine-trit
labels survive the earlier window. One of them has two uses. -/
namespace CollatzMarks.Spare
open Entrance Halving
open Second (Row Later)
variable {n r s i d : ℕ} {rows : List Row}

def New (r i t : ℕ) : Prop :=
  (r=4 ∧ i=1 ∧ t=10456) ∨
  (r=5 ∧ i=1 ∧ t∈[14454,16530,19221]) ∨
  (r=5 ∧ i=2 ∧ t=12301) ∨ (r=7 ∧ i=1 ∧ t=12301)

instance : Decidable (New r i n) := by unfold New;infer_instance

private def keep (r i : ℕ) (z : Row) := decide (
  z.tag+1<3^z.fee ∧ z.fee≤9 ∧
    (flags z.fee 15 (z.tag+1)=true ∨ (z.fee=9 ∧ New r i (z.tag+1))))

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2000000 in
private theorem census :
    line16_7.all (keep 4 1)=true ∧
    line16_5.all (keep 5 1)=true ∧
    line32_13.all (keep 4 1)=true ∧
    line32_7.all (keep 4 2)=true ∧
    line32_9.all (keep 5 1)=true ∧
    line32_5.all (keep 5 2)=true ∧
    line32_7.all (keep 6 1)=true ∧
    line32_5.all (keep 7 1)=true := by decide +kernel

private theorem narrow (q : Stage n r s)
    (miss : ¬Later n r d) (audit : rows.all (keep r i)=true) (mark : paid n d rows) :
    9≤d ∧ New r i (n%19683) := by
  obtain ⟨z,mem,tag⟩ := List.any_eq_true.mp mark
  have row := List.all_eq_true.mp audit z mem
  rw [keep,decide_eq_true_eq] at row
  rw [Row.matches,decide_eq_true_eq] at tag
  have bound := q.pos
  obtain ⟨below,_,kind⟩ := row
  have lift : n%3^z.fee=z.tag+1 := by
    have eq : n-1 ≡ z.tag [MOD 3^z.fee] :=
      tag.2.trans (Nat.mod_eq_of_lt (by omega : z.tag<3^z.fee)).symm
    have shifted := eq.add_right 1
    rw [Nat.sub_add_cancel (by omega)] at shifted
    exact (show n%3^z.fee=(z.tag+1)%3^z.fee from shifted).trans (Nat.mod_eq_of_lt below)
  rcases kind with already|⟨paid,good⟩
  · have carry : flags z.fee 15 n=true := by
      unfold flags at already ⊢
      rw [Nat.mod_eq_of_lt below] at already
      rwa [lift]
    have old := sound_flag q carry
    exact (miss (Second.initial q.turn q.long d (old.more tag.1))).elim
  rw [paid] at lift
  exact ⟨by omega,by rw [show (19683:ℕ)=3^9 by decide,lift];exact good⟩

theorem fresh (q : Stage n r s)
    (miss : ¬Later n r d) (way : Routes n r i d) : 9≤d ∧ New r i (n%19683) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := census
  rcases way with ⟨rfl,rfl,hit⟩|
    ⟨rfl,rfl,hit⟩|
    ⟨rfl,rfl,hit⟩|
    ⟨rfl,rfl,hit⟩|
    ⟨rfl,rfl,hit⟩|
    ⟨rfl,rfl,hit⟩|
    ⟨rfl,rfl,hit⟩|
    ⟨rfl,rfl,hit⟩
  · exact narrow q miss h₁ hit
  · exact narrow q miss h₂ hit
  · exact narrow q miss h₃ hit
  · exact narrow q miss h₄ hit
  · exact narrow q miss h₅ hit
  · exact narrow q miss h₆ hit
  · exact narrow q miss h₇ hit
  · exact narrow q miss h₈ hit

end CollatzMarks.Spare
