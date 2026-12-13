import CollatzMarks.Across.Tree

/-! Stop an incoming word at any intermediate value x. The suffix
already traversed backward spent s shortcut steps, h of them odd.
The remaining prefix must pay for the entire path. -/
namespace CollatzMarks.Across
open Reverse Thin
open private count_le from CollatzMarks.Window
open private odds_next from CollatzMarks.Thin
variable {s h n p i x : ℕ}

def Reach (s h x : ℕ) :=
  ∃ p, p%12=5 ∧ ∃ i, (shortcut^[i]) p=x ∧
    h+odds i p ≤ 12 ∧ 2^(s+i) < 3^(h+odds i p)

theorem reach_root (mark : n%12=5) : Reach 0 0 n ↔ Direct n 12 := by
  constructor
  · rintro ⟨p,rem,i,go,cap,gain⟩
    rw [Nat.zero_add,Nat.zero_add] at gain
    rw [Nat.zero_add] at cap
    have bound := (Side.scaled (Nat.add_sub_of_le (show odds i p ≤ i from count_le ..))).1
    rw [go] at bound
    have small := Nat.lt_of_mul_lt_mul_left
      (bound.trans_lt (Nat.mul_lt_mul_of_pos_right gain (Nat.succ_pos n)))
    obtain ⟨cost,hit⟩ := Incoming.profile_bill i p
    exact ⟨p,by omega,rem,_,hit.trans go,cost.trans_le cap⟩
  rintro ⟨p,lt,rem,j,hit,cap⟩
  obtain ⟨i,_,go,price,gain⟩ := short rem mark lt hit cap
  exact ⟨p,rem,i,go,by omega,by rw [Nat.zero_add,Nat.zero_add,price]; exact gain⟩

theorem bounds (hit : Reach s h x) : x%3≠0 ∧ s < 20 ∧ s ≤ h+7 := by
  obtain ⟨p,rem,i,rfl,cap,gain⟩ := hit
  have unit := SievePath.prime (by omega : p%3≠0) i
  have line : 2^(s+i) < 2^20 :=
    gain.trans_le ((Nat.pow_le_pow_right (by decide) cap).trans (by decide))
  have stop : s+i < 20 := by
    by_contra! bad; exact line.not_ge (Nat.pow_le_pow_right (by decide) bad)
  refine ⟨unit,by omega,?_⟩
  by_contra! bad
  have count : odds i p ≤ i := count_le ..
  have room : 3^(h+odds i p) ≤ 2^(h+odds i p+8) :=
    (by decide +kernel : ∀ j ∈ List.range 13, 3^j ≤ 2^(j+8)) _ (List.mem_range.mpr (by omega))
  exact gain.not_ge (room.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem fresh (mark : x%12=5) (cheap : 2^s < 3^h) (cap : h ≤ 12) : Reach s h x :=
  ⟨x,mark,0,rfl,cap,cheap⟩

theorem step (no : ¬(x%12=5 ∧ 2^s < 3^h)) :
    Reach s h x ↔ Reach (s+1) h (2*x) ∨
      (x%3=2 ∧ Reach (s+1) (h+1) ((2*x-1)/3)) := by
  constructor
  · rintro ⟨p,rem,i,hit,cap,gain⟩
    cases i with
    | zero =>
      rw [Function.iterate_zero_apply] at hit
      exact False.elim (no ⟨hit ▸ rem,gain⟩)
    | succ i =>
      rw [Function.iterate_succ_apply',shortcut] at hit
      rw [odds_next,oddUpdate] at cap gain
      rw [show s+(i+1)=s+1+i by omega] at gain
      split_ifs at hit cap gain
      · exact .inl ⟨p,rem,i,by omega,cap,gain⟩
      rw [show h+(odds i p+1)=h+1+odds i p by omega] at gain
      exact .inr ⟨by omega,p,rem,i,by omega,by omega,gain⟩
  rintro (⟨p,rem,i,go,cap,gain⟩|⟨odd,p,rem,i,go,cap,gain⟩)
  · refine ⟨p,rem,i+1,?_,?_,?_⟩
    · rw [Function.iterate_succ_apply',go]; simp [shortcut]
    · rw [odds_next,go]; simpa [oddUpdate] using cap
    rw [odds_next,go,oddUpdate,if_pos (by omega),show s+(i+1)=s+1+i by omega]
    exact gain
  have uneven : (2*x-1)/3%2 ≠ 0 := by omega
  refine ⟨p,rem,i+1,?_,?_,?_⟩
  · rw [Function.iterate_succ_apply',go,shortcut,if_neg uneven]; omega
  · rw [odds_next,go,oddUpdate,if_neg uneven]; omega
  rw [odds_next,go,oddUpdate,if_neg uneven,
    show h+(odds i p+1)=h+1+odds i p by omega,show s+(i+1)=s+1+i by omega]
  exact gain

theorem exhausted (no : ¬(x%12=5 ∧ 2^s < 3^12)) : ¬Reach s 12 x := by
  rintro ⟨p,mark,i,go,cap,gain⟩
  cases i with
  | zero =>
    rw [Function.iterate_zero_apply] at go
    exact no ⟨go ▸ mark,gain⟩
  | succ i =>
    change 12+(odds i (shortcut p)+oddUpdate p) ≤ 12 at cap
    rw [oddUpdate,if_neg (by omega)] at cap; omega

end CollatzMarks.Across
