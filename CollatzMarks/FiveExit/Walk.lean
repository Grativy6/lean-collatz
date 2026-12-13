import CollatzMarks.FiveExit.Entry

/-! The exceptional reverse residue already reaches the first
shortcut after x. Keep its ordinary odd count when prepending
steps. All remaining paths obey one estimate. -/
namespace CollatzMarks.FiveExit
open Reverse Thin
variable {l p x y z a h u v : ℕ}

def Known (p x a : ℕ) := ∃ j, 2*(collatzStep^[j]) p=3*x+1 ∧ oddMoves p j<a

theorem Known.back (yes : Known (shortcut p) x a) :
    Known p x (a+oddUpdate p) := by
  obtain ⟨i,eq,price⟩ := yes
  obtain ⟨fee,go⟩ := Incoming.profile_bill 1 p
  have first : odds 1 p=oddUpdate p := by simp [odds,shortcutProfile]
  rw [first,Function.iterate_one] at go
  rw [first] at fee
  refine ⟨1+oddUpdate p+i,?_,?_⟩
  · rw [Nat.add_comm,Function.iterate_add_apply,go,eq]
  rw [oddMoves_add,go,fee];omega

theorem Good.back (yes : Good l u (shortcut p) a h)
    (step : 3^(oddUpdate p)*v=2*u) : Good l v p (a+oddUpdate p) (h+1) := by
  obtain ⟨live,price⟩ := yes
  by_cases par : p%2=0
  · rw [oddUpdate,if_pos par,pow_zero,one_mul] at step
    have eq : p=2*shortcut p := by rw [shortcut,if_pos par];omega
    obtain ⟨pos,lim⟩ := twice live
    rw [←step,←eq] at pos lim
    refine ⟨pos,?_⟩
    rw [oddUpdate,if_pos par,add_zero]
    calc
      _ ≤ _ := Nat.mul_le_mul_left _ lim
      _ = 2*(144^a*cost u (shortcut p)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ price
      _ = _ := by ring
  rw [oddUpdate,if_neg par,pow_one] at step
  obtain ⟨pos,lim⟩ := backward live step (show 3*p+1=2*shortcut p by
    rw [shortcut,if_neg par];omega)
  refine ⟨pos,?_⟩
  rw [oddUpdate,if_neg par]
  calc
    _ = 2*144^a*(72*cost v p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lim
    _ = 98*(144^a*cost u (shortcut p)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ price
    _ = _ := by ring

theorem audit (allowed : Allowed l) (exit : 2*2^l*z=9*x+19) (long : l≤h)
    (hit : (shortcut^[h]) p=z) (tag : 115*2^l*z=3^(odds h p)*u+71) :
    Good l (2^(h-l)*u) p (odds h p) h ∨ Known p x (odds h p) := by
  induction h,long using Nat.le_induction generalizing p u with
  | base =>
    rw [←hit] at tag
    rw [Nat.sub_self,pow_zero,one_mul]
    rcases entry allowed tag with ok|⟨one,eq⟩
    · exact .inl ok
    rw [one,hit,eq] at tag
    rw [Nat.mul_assoc 115] at tag
    rw [Nat.mul_assoc 2] at exit
    exact .inr ⟨0,by rw [Function.iterate_zero_apply];omega,by rw [one,oddMoves];decide⟩
  | succ h li ih =>
    have price : odds (h+1) p=odds h (shortcut p)+oddUpdate p := rfl
    rw [Function.iterate_succ_apply] at hit
    rw [price,pow_add,Nat.mul_assoc (3^_)] at tag
    rw [price]
    rcases ih hit tag with ok|seen
    · exact .inl (ok.back (by rw [show h+1-l=h-l+1 by omega,pow_succ'];ring))
    exact .inr seen.back

end CollatzMarks.FiveExit
