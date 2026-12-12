import CollatzMarks.IntervalMap.Turn

/-! The first pair of adjacent nonconvergent starts. A failure at
any positive integer supplies such a pair without a gap hypothesis. -/
namespace CollatzMarks.IntervalMap
open PairMap

def Good (n : ℕ) := ReachesOne n ∨ ReachesOne (n+1)

structure First (n : ℕ) : Prop where
  pos : 0<n
  bad : ¬Good n
  earlier : ∀ m, 0<m → m<n → Good m

variable {x n m r : ℕ}

private theorem even (y : ℕ) : ReachesOne (2*y) ↔ ReachesOne y := by
  rw [←reachesOne_iterate_iff _ 1,show (collatzStep^[1]) (2*y)=y by simp [collatzStep]]

/-- The only earlier pair whose even member could be the same is
(2x−1,2x). Its odd member falls to the original row partner. -/
theorem Minimum.previous (bad : Minimum x) : ReachesOne (2*x-1) := by
  have mod4 := bad.mod_four
  obtain ⟨small,unit,_⟩ := RunPair.partner_facts mod4
  have hit : (collatzStep^[4]) (2*x-1)=RunPair.partner x := by
    change collatzStep (collatzStep (collatzStep (collatzStep (2*x-1))))=_
    simp only [collatzStep,Nat.even_iff,RunPair.partner]
    split_ifs <;> omega
  exact (reachesOne_iterate_iff _ 4).mp (hit.symm ▸ bad.earlier _ (by omega) small)

theorem Minimum.first (least : Minimum x) : First (2*x) := by
  have p := least.pos
  have bad : ¬ReachesOne (2*x) := fun yes => least.bad ((even x).mp yes)
  refine ⟨by omega,fun good => good.elim bad (fun yes => bad (least.twins.reachesOne_iff.mpr yes)),?_⟩
  intro m positive small
  by_cases last : m=2*x-1
  · exact .inl (last.symm ▸ least.previous)
  by_cases right : m%2=0
  · exact .inl (by
      have ok := (even (m/2)).mpr (least.earlier _ (by omega) (by omega))
      rwa [show 2*(m/2)=m by omega] at ok)
  exact .inr (by
    have ok := (even ((m+1)/2)).mpr (least.earlier _ (by omega) (by omega))
    rwa [show 2*((m+1)/2)=m+1 by omega] at ok)

/-- Exact correspondence, including the location of the pair. -/
theorem first_minimum : First n ↔ ∃ k, Minimum k ∧ n=2*k := by
  constructor
  · intro fail
    have bad : ¬ReachesOne n := fun h => fail.bad (.inl h)
    obtain ⟨k,_,least⟩ := Minimum.of_failure fail.pos bad
    have twin := least.first
    have l := le_of_not_gt fun h => fail.bad (twin.earlier n fail.pos h)
    have r := le_of_not_gt fun h => twin.bad (fail.earlier _ twin.pos h)
    exact ⟨k,least,by omega⟩
  rintro ⟨k,least,rfl⟩
  exact least.first

theorem First.of_failure (pos : 0<x) (bad : ¬ReachesOne x) : ∃ n, First n := by
  obtain ⟨_,_,least⟩ := Minimum.of_failure pos bad
  exact ⟨_,least.first⟩

theorem First.half (least : First n) (pos : 0<x) (small : 2*x<n) : ReachesOne x := by
  obtain ⟨k,bad,rfl⟩ := first_minimum.mp least
  exact bad.earlier _ pos (by omega)

theorem First.control (least : First n) {y : ℕ} (source : y=n ∨ y=n+1)
    (pos : 0<x) (meet : Meet y x) : n≤2*x := by
  by_contra! small
  have ok := meet.reachesOne_iff.mpr (least.half pos small)
  rcases source with rfl|rfl
  · exact least.bad (.inl ok)
  exact least.bad (.inr ok)

theorem First.refute (least : First n) (pos : 0<m) (small : m<n)
    (left : Meet n m ∨ Meet (n+1) m)
    (right : Meet n (m+1) ∨ Meet (n+1) (m+1)) : False := by
  have transfer {y : ℕ} (edge : Meet n y ∨ Meet (n+1) y) (yes : ReachesOne y) : Good n :=
    edge.elim (fun hit => .inl (hit.reachesOne_iff.mpr yes))
      (fun hit => .inr (hit.reachesOne_iff.mpr yes))
  exact least.bad ((least.earlier m pos small).elim (transfer left) (transfer right))

theorem first_iff : CollatzTarget ↔ ∀ n, ¬First n := by
  constructor
  · exact fun all n first => first.bad (.inl (all n first.pos))
  intro empty x pos
  change ReachesOne x
  by_contra bad
  obtain ⟨n,least⟩ := First.of_failure pos bad
  exact empty n least

/-- The slide applies to the supplied interval itself. -/
theorem back17 (t : ℕ) {s : ℕ} (lo : 10≤s) (hi : s≤14) :
    Live (row s) (8192*t) → Live (row 27) (12288*t) := by
  have ok := (Trial.uniform lo hi t).back
  simpa only [←Nat.mul_assoc] using ok

end CollatzMarks.IntervalMap
