import CollatzMarks.Mixed.FiftyFour

/-! The visit window is exact for every surplus from four through
ten. Its units are consecutive exponents, including the easy ones,
but only a single-even turn with a smaller arrival counts. -/
namespace CollatzMarks.Entrance
open Spectrum IntervalMap
variable {u r m d w : ℕ}

def Frequent (d w : ℕ) :=
  ∀ u, u%2=1 → ∀ m≥2, ∃ r, m≤r ∧ r<m+w ∧ Turn (start u r) r ∧ Has (start u r) r d

theorem sufficient (time : 4≤d) (size : 54≤w) : Frequent d w := by
  intro u odd m big
  obtain ⟨r,lo,hi,turn,pos,small,route⟩ := obtain_route odd m
  have yes : Has (start u r) r 4 := ⟨_,pos,small,(route.use turn (by omega)).1⟩
  exact ⟨r,lo,by omega,turn,yes.more time⟩

theorem bounded (odd : u%2=1) (size : 2≤m) :
    ∃ r, m≤r ∧ r<m+54 ∧ Turn (start u r) r ∧
      ∃ p>0, p<start u r ∧ ∃ i≤2*r+2, ∃ j≤2*r+12,
        (collatzStep^[i]) (start u r)=(collatzStep^[j]) p := by
  obtain ⟨r,lo,hi,turn,pos,small,route⟩ := obtain_route odd m
  exact ⟨r,lo,hi,turn,_,pos,small,(route.use turn (by omega)).2⟩

theorem hard_only (pos : 0<u) (turn : Turn (start u r) r) : 3^r*u%4=3 := by
  have a := ExitBudget.end_eq (start_eq pos r)
  obtain ⟨_,_,_,side⟩ := turn
  omega

private theorem zero_phase (r : ℕ) :
    (3^r*5%4=1 ∧ 2^r*5%3=2) ∨ (3^r*5%4=3 ∧ 2^r*5%3=1) := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ',pow_succ' 2,Nat.mul_assoc,Nat.mul_assoc 2];omega

private theorem high (late : 28≤r) : 2^(10+4)*3^10≤start 5 r := by
  have p := Nat.pow_le_pow_right (by decide : 0<2) late
  unfold start;norm_num at *;omega

private theorem muted : (List.range 9).all (fun j => !flags 3 5 (3*j))=true :=
  by decide +kernel

theorem no_three (late : 28≤r) (turn : Turn (start 5 r) r) : ¬Has (start 5 r) r 3 := by
  have side := hard_only (by decide) turn
  have eq := start_eq (by decide : 0<5) r
  have rem : start 5 r%3=0 := by have := zero_phase r;omega
  have h := high late
  have base : 2^(3+4)*3^3≤start 5 r := (by decide : 2^(3+4)*3^3 ≤ 2^(10+4)*3^10).trans h
  rw [classify turn (by omega) (by decide) base (by decide : 3^3<2^5)]
  let v := start 5 r%27/3
  have no := List.all_eq_true.mp muted v (List.mem_range.mpr (by unfold v;omega))
  have restore : 3*v%3^3=start 5 r%3^3 := by unfold v;norm_num;omega
  unfold flags at no ⊢
  rw [restore,Bool.not_eq_true'] at no
  exact fun yes => by rw [yes] at no;contradiction

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem quiet : (List.range 53).all (fun i =>
    (3^(84+i)*5%4 != 3) || !flags 10 16 (start 5 (84+i)))=true := by decide +kernel

theorem no_ten (lo : 84≤r) (hi : r<137) (turn : Turn (start 5 r) r) :
    ¬Has (start 5 r) r 10 := by
  have side := hard_only (by decide) turn
  have no := List.all_eq_true.mp quiet (r-84) (List.mem_range.mpr (by omega))
  rw [show 84+(r-84)=r by omega,side] at no
  rw [classify turn (by omega) (by decide) (high (by omega)) (by decide : 3^10<2^16)]
  simpa using no

theorem exact_width (cap : d≤10) : Frequent d w ↔ 4≤d ∧ 54≤w := by
  refine ⟨?_,fun h => sufficient h.1 h.2⟩
  intro all
  obtain ⟨r,lo,hi,turn,h⟩ := all 5 (by decide) 84 (by decide)
  constructor
  · by_contra! low
    exact no_three (by omega) turn (h.more (by omega))
  by_contra! small
  exact no_ten lo (by omega) turn (h.more cap)

end CollatzMarks.Entrance
