import CollatzMarks.ShortReturn.Ray

/-! At the indicated group the odd observation already has a short checkpoint
return. The optimum of the earlier grouped test saves first at the next group. -/
namespace CollatzMarks.ShortReturn
open Cluster Cluster.Repeated

theorem delay_next (k n : ℕ) :
    delay (k+1) n=delay k n+index (arrival k n) := by
  induction k generalizing n with
  | zero => simp [delay,arrival]
  | succ k ih =>
    rw [delay,ih,delay,arrival,arrival,Function.iterate_succ_apply,Nat.add_assoc]

theorem index_bound {w d : ℕ} (h : 2^d∣w+1) : 2*d ≤ index w := by
  obtain ⟨e,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : w+1≠0)
  rw [(decode eq odd).1]
  suffices d≤e by omega
  by_contra! bad
  have more := (pow_dvd_pow 2 bad).trans h
  rw [eq,pow_succ] at more
  have even := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos e) more
  have o := Nat.odd_iff.mp odd
  omega

set_option maxRecDepth 8000

/-- The unmarked predecessor works on the first line only. On
the second line even allowing a multiple of three will not suffice. -/
theorem immediate (f : Family) (z : ℕ) :
    (∃ p<start f z, collatzStep p=2*sample f z) ↔ f=.small := by
  rw [one_step (bounds f z).2.1]
  cases f
  · exact iff_of_true (by norm_num [sample,param,start,power,residue];omega) rfl
  · exact iff_of_false (by norm_num [sample,param,start,power,residue];omega) (by intro e;cases e)

theorem intermediate (z : ℕ) :
    ∃ a<start .small z, a%3≠0 ∧ collatzStep a=2*sample .small z := by
  have hi := (bounds .small z).2.1
  have h := (one_step hi).mp ((immediate .small z).mpr rfl)
  exact (eligible_step hi).mpr ⟨.inr (by unfold sample;omega),h.2⟩

theorem first_pick {f : Family} {z t d : ℕ} (same : start f z=input f t) (h : 2^d∣sample f z+1) :
    let n := start f z
    let k := groups f
    arrival k n=sample f z ∧ 2*k+delay k n=time f+1 ∧
    (∀ j, 1≤j → j≤k → n≤pick (arrival j n)) ∧
    pick (arrival (k+1) n) ≤ mate f z ∧ time f+3+2*d≤2*(k+1)+delay (k+1) n := by
  have wait := elapsed f t
  rw [←same] at wait
  have go := ordinary (groups f) (start f z)
  rw [wait] at go
  have eq := go.symm.trans (meeting f z).2.2.2.2.2.1
  have next : arrival (groups f+1) (start f z)=jump (sample f z) := by
    rw [←eq,arrival,Function.iterate_succ_apply'];rfl
  dsimp only
  refine ⟨eq,wait,?_,?_,?_⟩
  · intro j lo hi
    by_cases e : j=groups f
    · rw [e,eq]
      exact le_trans (bounds f z).2.1 (guarded (by unfold sample;omega))
    rw [same]
    exact before f t j lo (by omega)
  · rw [next]
    exact (minimum (forward (by unfold sample;omega : sample f z%3≠0))).2.2 _
      (.inr (meeting f z).2.2.2.2.2.2) (by unfold mate;omega)
  · rw [delay_next,eq]
    have := index_bound h
    omega

end CollatzMarks.ShortReturn
