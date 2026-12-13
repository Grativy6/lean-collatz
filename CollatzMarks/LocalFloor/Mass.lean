import CollatzMarks.LocalFloor.Residual

/-! Each removed label contributes only the children that passed
the earlier scores. The clock correction at 236201 remains in
both totals. -/
namespace CollatzMarks.LocalFloor
open Finset Thin SievePath
variable {a d : ℕ}

def cost (d : ℕ) (x : Label) :=
  if x=key 236201 then (rest d).card else (survivors x.1 d).card

theorem cost_eq (low : a<4478976) (deep : 33≤d) :
    cost d (key a)=(screen a d).card := by
  unfold cost screen
  simp only [unique a low 236201 (by decide)]
  by_cases h : a=236201
  · rw [if_pos h,if_pos ⟨h,deep⟩]
  rw [if_neg h,if_neg (by simp [h])]
  exact (SievePath.row_size a d).symm

noncomputable def size (d : ℕ) := ∑ x∈live, cost d x

private theorem raw (d : ℕ) : (∑ x∈old,(survivors x.1 d).card)=cells d :=
  oldSum (fun i => (survivors i d).card)

private theorem combine (d : ℕ) (x : Label) :
    cost d x+(if x=key 236201 then (slice 236201 33 SievePath.key d).card else 0) =
    (survivors x.1 d).card := by
  unfold cost
  split
  · next h =>
    subst x
    rw [Nat.add_comm,size_rest]
    exact SievePath.row_size 236201 d
  exact Nat.add_zero _

theorem old_mass (d : ℕ) : (∑ x∈old,cost d x)=improved d := by
  have same := Finset.sum_congr (s₁:=old) (s₂:=old) rfl (fun i _ => combine d i)
  rw [sum_add_distrib,sum_ite_eq',if_pos ((mem_sdiff.mp old_home).1),raw] at same
  exact Nat.add_right_cancel (same.trans (corrected d).symm)

theorem loss (d : ℕ) :
    (∑ x∈deleted,cost d x)=width d 5+2*width d 6+width d 7 := by
  have val (i t : ℕ) (ne : i≠681) : cost d (i,t)=width d (odds 11 i) := by
    rw [cost,if_neg (by intro e;exact ne (congrArg Prod.fst e)),width_eq]
  rw [deleted,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,
    val 217 _ (by decide),val 1281 _ (by decide),val 337 _ (by decide),val 1785 _ (by decide)]
  rw [show odds 11 217=6 by decide +kernel,show odds 11 1281=6 by decide +kernel,
    show odds 11 337=7 by decide +kernel,show odds 11 1785=5 by decide +kernel]
  omega

theorem account (d : ℕ) :
    size d+(width d 5+2*width d 6+width d 7)=improved d := by
  rw [←loss,←old_mass]
  exact Finset.sum_sdiff included

def removed352 : ℕ :=
  2392195176530176331852460724445028318370117130195233706361732663015348310938936744971943215012810444

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16384 in
theorem at352 : size 352+removed352=improved 352 := by
  have h : width 352 5+2*width 352 6+width 352 7=removed352 := by decide +kernel
  simpa only [h] using account 352

end CollatzMarks.LocalFloor
