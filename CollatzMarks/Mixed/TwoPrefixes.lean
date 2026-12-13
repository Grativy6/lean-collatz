import CollatzMarks.Mixed.Entrance

/-! The two initial runs feed a single turn. Uniformly in their
length, a fixed partner must already have contacted a short prefix
on one of the two sides whenever the mirror threshold blocks entry. -/
namespace CollatzMarks.Entrance
open Reverse Mirror PairArrival ExitBudget IntervalMap
variable {k n p d r m i j a x : ℕ}

theorem common (turn : Turn k r) (long : 2≤r) :
    Seen p k d (2*r+2) ↔ Seen p (2*k+1) d (2*r+3) := by
  obtain ⟨left,bill⟩ := left_path turn
  obtain ⟨right,cost⟩ := pair_path turn long (.inr rfl)
  rw [at_last,at_last,left,right,bill,cost]

theorem both (small : p<k) (turn : Turn k r) (long : 2≤r) :
    Seen p k d (2*r+2) ↔ Seen p k d (2*r) ∨ Seen p (2*k+1) d (2*(r+1)) := by
  refine ⟨?_,?_⟩
  · obtain ⟨size,odd,left,right⟩ := sizes turn long
    obtain ⟨go,bill⟩ := left_path turn
    obtain ⟨u,base,_,_⟩ := turn
    have run : 2^(r+1)∣2*k+1+1 := ⟨u,by rw [pow_succ',Nat.mul_assoc,←base];omega⟩
    rw [at_last,at_last,at_last,go,bill,rise_count ⟨u,base⟩,rise_count run]
    unfold endValue at left right
    rw [left,right,show r+1+d=r+d+1 by omega]
    intro hit
    by_contra! none
    have l := ((blocks small).mpr none.1).halve size (.inl odd)
    have h := (blocks small).mpr none.2
    exact (blocks small).mp (l.join h size) hit
  rintro (h|h)
  · exact h.extend (by omega)
  · exact (common turn long).mpr (h.extend (by omega))

theorem final_half (small : p<k) (turn : Turn k r) (long : 2≤r) :
    Seen p k d (2*r+3) ↔ Seen p k d (2*r+2) := by
  refine ⟨?_,fun h => h.extend (by omega)⟩
  obtain ⟨size,odd,_,_⟩ := sizes turn long
  obtain ⟨go,bill⟩ := left_path turn
  have z : joint k r=3*halfway k r+1 := rfl
  rw [at_last,at_last,Function.iterate_succ_apply',oddMoves,go,bill,
    collatzStep,if_pos (by rw [Nat.even_iff];omega),oddUpdate,if_pos (by omega),add_zero]
  intro yes
  by_contra no
  have h := (blocks small).mpr no
  rw [show joint k r=2*(joint k r/2) by omega] at h
  exact (blocks small).mp (h.halve (by omega) (.inr (by omega))) yes

theorem two_prefixes (small : p<k) (turn : Turn k r) (long : 2≤r)
    (pos : 0<m) (fit : m≤r) (toll : ¬Possible false (m+1) d) :
    Seen p k d (2*r+3) ↔ Seen p k d (2*m-1) ∨ Seen p (2*k+1) d (2*m-1) := by
  rw [final_half small turn long,both small turn long]
  obtain ⟨u,base,_,_⟩ := turn
  have run : 2^(r+1)∣2*k+1+1 := ⟨u,by rw [pow_succ',Nat.mul_assoc,←base];omega⟩
  rw [compress small ⟨u,base⟩ pos fit toll,compress (by omega : p<2*k+1) run pos (by omega) toll]

theorem uniform (d : ℕ) :
    ∃ m>0, ∀ k r, Turn k r → 2≤r → m≤r → ∀ p<k,
      (Seen p k d (2*r+3) ↔ Seen p k d (2*m-1) ∨ Seen p (2*k+1) d (2*m-1)) := by
  obtain ⟨m,pos,stop⟩ := finite_prefix d
  exact ⟨m,pos,fun _ _ turn long fit _ small => two_prefixes small turn long pos fit stop⟩

theorem depth_two (d : ℕ) : Possible false 2 d ↔ 9≤d := by
  have no := (noMirror_complete (r:=2) (h:=4) (n:=12) (by decide +kernel)).mp
    (by decide +kernel)
  rw [first_clock (r:=2) (h:=5) (a:=15) (by decide) (by decide +kernel)
    (by decide +kernel) (fun a t hit ct => no a t hit ct)]
  by_cases hi : 9≤d
  · have enough : 1*2^d*(2^5*4)<3^d*2^2 := by
      induction d,hi using Nat.le_induction with
      | base => decide
      | succ d _ ih => rw [pow_succ,pow_succ 3];omega
    exact iff_of_true ⟨by omega,enough⟩ hi
  interval_cases d <;> decide

theorem short_view (small : p<k) (turn : Turn k r) (long : 2≤r) (cap : d≤8) :
    Seen p k d (2*r+3) ↔ Seen p k d 1 ∨ Seen p (2*k+1) d 1 :=
  two_prefixes small turn long (by decide : 0<1) (by omega)
    (fun h => (by omega : ¬9≤d) ((depth_two d).mp h))

end CollatzMarks.Entrance
