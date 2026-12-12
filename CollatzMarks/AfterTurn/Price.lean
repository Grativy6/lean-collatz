import CollatzMarks.AfterTurn.Branches

/-! At the first available original clock the incoming path has to
use the other odd parent. It has an exact price and a unique cheapest
sender. -/
namespace CollatzMarks.AfterTurn
open ExitBudget PairMap

variable {v d p i j J : ℕ}

def Paid (v d J : ℕ) :=
  ∃ p<start v, ∃ i≤leftTime d, ∃ j≤J,
    (collatzStep^[i]) (start v)=(collatzStep^[j]) p

/-- Counting the actual odd moves makes the trit requirement
independent of the length of the second rise. -/
theorem route (long : 3≤d) (high : 2^d∣exitValue v+1) (trits : 3^((J+1)/2)∣v)
    (small : p<start v) (li : i≤leftTime d) (lj : j≤J)
    (meet : (collatzStep^[i]) (start v)=(collatzStep^[j]) p) :
    i=leftTime d ∧ peak v d%4=0 ∧
    ∃ s, j=s+2 ∧ (collatzStep^[s]) p=base v d := by
  have early : Clear (start v) (9+2*d) J :=
    seven.clear (entry v) (by omega : 0<d) high
      (pay_trits (J:=J) trits 4)
  have exactTime : i=leftTime d := by
    by_contra! notEq
    exact early p small i (by unfold leftTime at *;omega) j lj meet
  subst i
  refine ⟨rfl,?_⟩
  have even : peak v d%2=0 := by
    by_contra! odd
    obtain ⟨u,startEq⟩ := high
    have height : peak v d+1=3^d*u := end_eq startEq
    have par := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow (n:=d))
    have two : u%2=0 := by
      have eq : (3^d*u)%2=0 := by omega
      rwa [Nat.mul_mod,par,one_mul,Nat.mod_mod] at eq
    have extra : 2^(d+1)∣exitValue v+1 := by
      refine ⟨u/2,?_⟩
      rw [pow_succ,Nat.mul_assoc,show 2*(u/2)=u by omega,startEq]
    have more : Clear (start v) (9+2*(d+1)) J :=
      seven.clear (entry v) (Nat.succ_pos d) extra
        (pay_trits (J:=J) trits 4)
    exact more p small (leftTime d) (by unfold leftTime;omega) j lj meet
  rw [after_step,collatzStep,if_pos (Nat.even_iff.mpr even)] at meet
  have highY := high_base high long
  have triple := compare high
  cases j with
  | zero => rw [Function.iterate_zero_apply] at meet;omega
  | succ j =>
    rw [Function.iterate_succ_apply',collatzStep] at meet
    split at meet
    · rename_i par
      rw [Nat.even_iff] at par
      exact False.elim (early p small (9+2*d) le_rfl j (by omega)
        (by rw [before];omega))
    rename_i par
    rw [Nat.even_iff] at par
    refine ⟨by omega,?_⟩
    cases j with
    | zero => rw [Function.iterate_zero_apply] at meet;omega
    | succ j =>
      refine ⟨j,rfl,?_⟩
      rw [Function.iterate_succ_apply',collatzStep] at meet par
      split at par
      · rename_i good
        rw [if_pos good] at meet
        rw [Nat.even_iff] at good;omega
      rename_i bad
      rw [if_neg bad] at meet
      rw [Nat.even_iff] at bad;omega

open private count_le from CollatzMarks.Window

/-- No competing sender can use the remainder of a larger budget.
The trit hypothesis is on that budget, not on a hidden path. -/
theorem only (long : 3≤d) (high : 2^d∣exitValue v+1)
    (trits : 3^((J+1)/2)∣v) (small : p<start v)
    (li : i≤leftTime d) (lj : j≤J)
    (meet : (collatzStep^[i]) (start v)=(collatzStep^[j]) p) :
    peak v d%4=0 ∧ i=leftTime d ∧ rightTime d≤j ∧ p=offer v := by
  obtain ⟨first,side,s,rfl,hit⟩ := route long high trits small li lj meet
  have res : base v d%3=2 := by
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
    exact (Mirror.branch (rise_at high)).2.2.2
  obtain ⟨m,len,reached⟩ := finish (res.trans_ne (by decide)) hit
  have count := count_le m p
  rcases le_or_gt m d with le|gt
  · obtain ⟨clock,who⟩ := price small res (Mirror.row (rise_at high)) (by omega) hit
    exact ⟨side,first,by unfold rightTime;omega,who⟩
  have need : 3^((shortcutProfile m p).1-d)∣27*v :=
    dvd_mul_of_dvd_right ((pow_dvd_pow 3 (by omega :
      (shortcutProfile m p).1-d≤(J+1)/2)).trans trits) _
  have bound : start v≤p := six.late (by decide) gt (rise_at high) need
    ((end_rise (rise_at high)).trans reached.symm)
  exact False.elim (small.not_ge bound)

theorem unique (long : 3≤d) (high : 2^d∣exitValue v+1)
    (trits : 3^((rightTime d+1)/2)∣v) (small : p<start v)
    (li : i≤leftTime d) (lj : j≤rightTime d)
    (meet : (collatzStep^[i]) (start v)=(collatzStep^[j]) p) :
    peak v d%4=0 ∧ i=leftTime d ∧ j=rightTime d ∧ p=offer v := by
  obtain ⟨side,first,price,who⟩ := only long high trits small li lj meet
  exact ⟨side,first,le_antisymm lj price,who⟩

theorem paid_iff (long : 3≤d) (high : 2^d∣exitValue v+1) (trits : 3^((J+1)/2)∣v) :
    Paid v d J ↔ peak v d%4=0 ∧ rightTime d≤J := by
  constructor
  · rintro ⟨p,small,i,li,j,lj,meet⟩
    obtain ⟨side,_,price,_⟩ := only long high trits small li lj meet
    exact ⟨side,price.trans lj⟩
  rintro ⟨ok,clock⟩
  exact ⟨offer v,(smaller v).2,leftTime d,le_rfl,rightTime d,clock,hit high ok⟩

theorem no_unit (long : 3≤d) (high : 2^d∣exitValue v+1)
    (trits : 3^((J+1)/2)∣v) (small : p<start v) (unit : p%3≠0)
    (li : i≤leftTime d) (lj : j≤J) :
    (collatzStep^[i]) (start v)≠(collatzStep^[j]) p := by
  intro hit
  have eq := (only long high trits small li lj hit).2.2.2
  unfold offer at eq
  omega

end CollatzMarks.AfterTurn
