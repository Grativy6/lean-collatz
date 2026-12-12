import CollatzMarks.IntervalMap.Stride
import CollatzMarks.ExitBudget.Turn
import CollatzMarks.IntervalCertificate

/-! The first failure and the first pair of failures use the same
minimum. Here we compute the first ordinary equal clock on the pair. -/
namespace CollatzMarks.IntervalMap
open ExitBudget Reverse

structure Minimum (n : ℕ) : Prop where
  pos : 0<n
  bad : ¬ReachesOne n
  earlier : ∀ m, 0<m → m<n → ReachesOne m

variable {k r u x : ℕ}

theorem Minimum.of_failure (pos : 0<x) (bad : ¬ReachesOne x) :
    ∃ k≤x, Minimum k := by
  classical
  have ex : ∃ n, 0<n ∧ ¬ReachesOne n := ⟨x,pos,bad⟩
  obtain ⟨p,f⟩ := Nat.find_spec ex
  refine ⟨_,Nat.find_min' ex ⟨pos,bad⟩,p,f,fun m pm lt => ?_⟩
  by_contra no
  exact lt.not_ge (Nat.find_min' ex ⟨pm,no⟩)

theorem Minimum.large (fail : Minimum k) : 4478976<k := by
  by_contra! le
  exact fail.bad (reaches_one_through_period _ fail.pos le)

theorem Minimum.floor (fail : Minimum k) {n : ℕ} (pos : 0<n) (hit : Meet k n) : k≤n :=
  le_of_not_gt fun lt => fail.bad (hit.reachesOne_iff.mpr (fail.earlier n pos lt))

theorem Minimum.mod_four (fail : Minimum k) : k%4=3 := by
  have big := fail.large
  have h (i : ℕ) := fail.floor (iter_pos fail.pos i) ⟨i,0,rfl⟩
  have odd : k%2≠0 := by
    intro even
    have cut : k≤collatzStep k := h 1
    rw [collatzStep,if_pos (Nat.even_iff.mpr even)] at cut
    omega
  by_contra bad
  have cut : k≤collatzStep (collatzStep (collatzStep k)) := h 3
  have eq : collatzStep k=3*k+1 := by simp [collatzStep,Nat.even_iff,odd]
  rw [eq,show collatzStep (3*k+1)=(3*k+1)/2 by
    rw [collatzStep,if_pos (by rw [Nat.even_iff];omega)],
    collatzStep,if_pos (by rw [Nat.even_iff];omega)] at cut
  omega

theorem Minimum.turn (fail : Minimum k) :
    ∃ r u, 2≤r ∧ k+1=2^r*u ∧ u%2=1 ∧ endValue k r%4=2 := by
  obtain ⟨r,u,odd,start⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k+1≠0)
  have mod4 := fail.mod_four
  have high : 2≤r := by
    by_contra! low
    have := Nat.odd_iff.mp odd
    interval_cases r <;> norm_num at start <;> omega
  refine ⟨r,u,high,start,Nat.odd_iff.mp odd,?_⟩
  have e := end_eq start
  have residue := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow (n:=r) |>.mul odd)
  by_contra wrong
  obtain ⟨small,unit,hit,_⟩ := pair_clock high start (by omega)
  exact small.not_ge (fail.floor (by omega) ⟨_,_,hit.symm⟩)

private theorem initial (start : k+1=2^r*u) :
    (collatzStep^[2*r+1]) (2*k)=endValue k r ∧
    (collatzStep^[2*r+1]) (2*k+1)=6*endValue k r+4 ∧
    (collatzStep^[2*r+2]) (2*k+1)=3*endValue k r+2 := by
  have up : 2*k+1+1=2^r*(2*u) := by rw [Nat.mul_left_comm,←start];omega
  have a := end_eq up
  have b := end_eq start
  rw [Nat.mul_left_comm] at a
  have first : endValue (2*k+1) r=2*endValue k r+1 := by omega
  have next : (collatzStep^[2*r+1]) (2*k+1)=6*endValue k r+4 := by
    rw [Function.iterate_succ_apply']
    change collatzStep (endValue (2*k+1) r)=_
    rw [first,collatzStep,if_neg (by rw [Nat.even_iff];omega)]
    omega
  refine ⟨?_,next,?_⟩
  · rw [Function.iterate_succ_apply,show collatzStep (2*k)=k by simp [collatzStep]];rfl
  rw [Function.iterate_succ_apply',next,collatzStep,if_pos (by rw [Nat.even_iff];omega)]
  omega

theorem first_contact (start : k+1=2^r*u) (turn : endValue k r%4=2) :
    (collatzStep^[2*r+3]) (2*k)=(collatzStep^[2*r+3]) (2*k+1) ∧
    ∀ i<2*r+3, (collatzStep^[i]) (2*k)≠(collatzStep^[i]) (2*k+1) := by
  constructor
  · obtain ⟨one,_,two⟩ := initial start
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' collatzStep (2*r+2) (2*k+1),
      two,Function.iterate_succ_apply',one]
    simp only [collatzStep,Nat.even_iff]
    split_ifs <;> omega
  intro i lt
  by_cases zero : i=0
  · subst i;simp
  let j := (i-1)/2
  have le : j≤r := by unfold j;omega
  have early : k+1=2^j*(2^(r-j)*u) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le le,start]
  obtain ⟨l,m,n⟩ := initial early
  have cases : i=2*j+1 ∨ i=2*j+2 := by unfold j;omega
  rcases cases with e|e
  · rw [e,l,m];omega
  rw [e,n,Function.iterate_succ_apply',l,collatzStep]
  split <;> omega

theorem Minimum.twins (fail : Minimum k) : Meet (2*k) (2*k+1) := by
  obtain ⟨r,u,_,start,_,turn⟩ := fail.turn
  exact ⟨_,_,(first_contact start turn).1⟩

end CollatzMarks.IntervalMap
