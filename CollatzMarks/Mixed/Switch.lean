import CollatzMarks.PairArrival.Grid

/-! An incoming path can aim for the neighbour of a later state.
The length of the ensuing odd run is not bounded in advance. -/
namespace CollatzMarks.Mixed
open IntervalMap AfterTurn ExitBudget

variable {k x p : ℕ}

/-- One of two meetings always occurs. An even input halves directly.
For an odd input the residue at the end of its run determines which
meeting is guaranteed. No exclusivity is claimed. -/
theorem fork (x : ℕ) : Meet x (x/2) ∨ Meet x (3*x+2) := by
  by_cases even : x%2=0
  · exact .inl ⟨1,0,by simp [collatzStep,Nat.even_iff,even]⟩
  obtain ⟨r,u,odd,start⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x+1≠0)
  have pos : 0<r := by
    by_contra! no
    rw [show r=0 by omega,pow_zero,one_mul] at start
    have := Nat.odd_iff.mp odd
    omega
  have e := end_eq start
  have par := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow (n:=r) |>.mul odd)
  by_cases deep : endValue x r%4=0
  · exact .inl (DoubleExit.parent ⟨r,pos,⟨u,start⟩,deep⟩)
  have link : Meet (2*x) (2*x+1) := ⟨_,_,(first_contact start (by omega)).1⟩
  have half : Meet x (2*x) := ⟨0,1,by simp [collatzStep]⟩
  have other : Meet (2*x+1) (3*x+2) := ⟨_,0,(ordinary_shortcut _).trans (PairArrival.head _)⟩
  exact .inr ((half.trans link).trans other)

/-- A fixed pair of candidates with no preset meeting clock. -/
theorem switch (original : Meet k x) (incoming : Meet p (3*x+2))
    (live : 2≤x) (near : x<2*k) (pos : 0<p) (small : p<k) :
    ∃ y>0, y<k ∧ (y=x/2 ∨ y=p) ∧ Meet k y := by
  rcases fork x with h|h
  · exact ⟨x/2,by omega,by omega,.inl rfl,original.trans h⟩
  exact ⟨p,pos,small,.inr rfl,(original.trans h).trans incoming.symm⟩

/-- Every higher part of this binary label has a smaller partner.
The intermediate value can begin an arbitrarily long odd run. -/
theorem binary_line (q : ℕ) :
    let k := 32768*q+26367
    let x := 59049*q+47516
    let p := 27648*q+22247
    ∃ y>0, y<k ∧ (y=x/2 ∨ y=p) ∧ Meet k y := by
  have left := ordinary_profile 15 q 26367
  rw [show shortcutProfile 15 26367=(10,47516) by decide +kernel] at left
  have right := ordinary_profile 10 (27*q) 22247
  rw [show shortcutProfile 10 22247=(8,142550) by decide +kernel] at right
  change (collatzStep^[25]) (32768*q+26367) = 59049*q+47516 at left
  change (collatzStep^[18]) (1024*(27*q)+22247) = 6561*(27*q)+142550 at right
  have incoming : Meet (27648*q+22247) (3*(59049*q+47516)+2) := by
    refine ⟨18,0,?_⟩
    rw [Function.iterate_zero_apply,show 27648*q=1024*(27*q) by ring,right]
    ring
  exact switch (x:=59049*q+47516) (k:=32768*q+26367) ⟨25,0,left⟩ incoming
    (by omega) (by omega) (by omega) (by omega)

end CollatzMarks.Mixed
