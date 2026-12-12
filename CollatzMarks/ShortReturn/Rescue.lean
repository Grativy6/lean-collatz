import CollatzMarks.ShortReturn.Silence

/-! A bounded observation shrinks the domain on which the old
unbounded descent is still needed. This is a reduction only. -/
namespace CollatzMarks.ShortReturn
open Cluster Cluster.Repeated RunPair

/-- Ordinary clock length and retained depth need not be related.
The individual starts may and in general do change with the bounds. -/
theorem arbitrary_wait (f : Family) (depth wait B : ℕ) :
    ∃ q z, let n := Exit.start q
           let k := groups f
           B<n ∧ retained depth q ∧ ¬Wide.entered q ∧ ¬APath.Ever q ∧
           ReachesOne n ∧ n=start f z ∧ mate f z<n ∧ mate f z%12=5 ∧
           ClockGap.Reading false n (mate f z) (time f) 6 (time f) 6 (2*sample f z) ∧
           (∀ i≤time f+1+2*wait, n≤(collatzStep^[i]) n ∧
             (signals n ((collatzStep^[i]) n) ↔ i=time f+1)) ∧
           (∀ j, 1≤j → j≤k → n≤pick (arrival j n)) ∧
           pick (arrival (k+1) n)<n ∧ time f+3+2*wait≤2*(k+1)+delay (k+1) n := by
  obtain ⟨q,z,t,hi,ok,out,done,_,stuck,eq,same,div,_⟩ :=
    select f (depth+wait) 3 B (by decide)
  have smaller : retained depth q := by
    exact ⟨⟨⟨⟨Exit.earlier ok.1.1.1.1 (by omega),ok.1.1.1.2⟩,ok.1.1.2⟩,ok.1.2⟩,ok.2⟩
  have h := (pow_dvd_pow 2 (Nat.le_add_left wait depth)).trans div
  obtain ⟨_,_,before',price,late⟩ := first_pick same h
  obtain ⟨lt,mark,_⟩ := meeting f z
  refine ⟨q,z,hi,smaller,out,stuck,done,eq,?_⟩
  rw [eq]
  exact ⟨lt,mark,rectangle f z,fun i le => ⟨no_dip h i le,isolated same h i le⟩,
    before',price.trans_lt lt,late⟩

def quiet (n limit : ℕ) : Prop :=
  ∀ i≤limit, ¬signals n ((collatzStep^[i]) n)

/-- Preserve the original ordinary target. The only outstanding
domain here has neither an earlier price saving nor a short signal
inside the chosen window. The two-level test may take its own time. -/
theorem reduced (depth window : ℕ → ℕ) :
    CollatzTarget ↔ ∀ q, retained (depth q) q → ¬APath.Ever q →
      quiet (Exit.start q) (window q) →
      ∃ k, pick (arrival (k+1) (Exit.start q)) < Exit.start q := by
  constructor
  · intro all q ok _ _
    obtain ⟨k,h⟩ := (descent_two depth).mp all q ok
    have src := (Origin.exact_source ..).mp (Exit.read_source (Cluster.both ok).2.1.1.1)
    refine ⟨k,?_⟩
    rwa [arrival,Function.iterate_succ_apply,(price src).1]
  intro test
  apply LeastUnitFailure.iff_none.mpr
  intro n fail
  obtain ⟨q,same,pass,yes,no⟩ := Exit.obstruction fail
  have none : ¬APath.Ever q := by
    rintro ⟨d,less⟩
    rw [(TwoEarlier.keeps fail same pass yes no 0 d).2] at less
    omega
  have silent : quiet (Exit.start q) (window q) := by
    rw [same]
    exact fun i _ => forbidden (i:=i) fail rfl
  obtain ⟨k,lt⟩ := test _ (picked fail same pass yes no _) none silent
  rw [same] at lt
  obtain ⟨_,unit,i,_,hit⟩ := compare fail.unit (k+1)
  exact fail.no_meeting lt unit ⟨_,_,hit⟩

end CollatzMarks.ShortReturn
