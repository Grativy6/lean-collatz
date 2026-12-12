import CollatzMarks.Alternates.Prior

/-! For each of the seventeen additional residues the new test
has real work to do outside all the earlier fixed windows. -/
namespace CollatzMarks.Alternates
open LongReturn Cluster Cluster.Repeated
open private shift_multiple from CollatzMarks.DeepAncestors

def index (n : ℕ) := (n-275607850087)/293534171136

def catches (n : ℕ) := original (index n)=n ∧ saves (index n)
instance (n : ℕ) : Decidable (catches n) := by unfold catches;infer_instance

theorem catches_iff (q : ℕ) : catches (original q) ↔ saves q := by
  have eq : index (original q)=q := by
    rw [index,original,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]
  rw [catches,eq];exact and_iff_right rfl

theorem rules_out {n : ℕ} (win : catches n) : ¬LeastUnitFailure n := by
  intro bad
  exact excludes win.2 (by rw [win.1];exact bad)

def added (d : ℕ) := d<27 ∧ d%3≠0 ∧ d≠25
instance (d : ℕ) : Decidable (added d) := by unfold added;infer_instance

theorem count_added : (List.range 27).countP (fun d => decide (added d))=17 := by
  decide +kernel

/-- All choices below leave the original input fixed at the point
of use. This theorem constructs examples to show strict inclusion. -/
theorem useful {d : ℕ} (new : added d) (depth window B : ℕ) :
    ∃ t, let q := sub d t
         let n := original q
         B<n ∧ Survives depth window n ∧ ReachesOne n ∧ catches n ∧
           ¬(∃ p j, Marked q p j) := by
  let a := depth+window
  obtain ⟨x,dv⟩ := shift_multiple (((by decide : Nat.Coprime 3 2).pow_left 59).pow_right a)
    (Nat.two_pow_pos a) (13472610+14348907*sub d 0)
  obtain ⟨j,le,go⟩ := Progression.convergent_in_every_address (27+a) 51
    (original (sub d x)) (B+1)
  let t := x+2^a*j
  have eq : original (sub d t) = original (sub d x)+2^(27+a)*3^51*j := by
    rw [(scale d t).1,(scale d x).1,pow_add 2]
    unfold t;ring
  have up := Nat.le_mul_of_pos_left j (by positivity : 0<2^(27+a)*3^51)
  have long : 2^(17+a)∣Mirror.raised (base (sub d t))+1 := by
    rw [(scale d t).2,pow_add 2]
    apply Nat.mul_dvd_mul (dvd_refl _)
    rw [show 13472610+14348907*sub d 0+3^59*t =
        (13472610+14348907*sub d 0+3^59*x)+2^a*(3^59*j) by unfold t;ring]
    exact dvd_add dv (dvd_mul_right ..)
  obtain ⟨lane,_,ready,no⟩ := profile new.1 t
  have absent := mt no.mp new.2.2
  refine ⟨t,?_,prior lane long absent,eq.symm ▸ go,(catches_iff _).mpr (ready.mpr new.2.1),
    mt (decision _).2.mp absent⟩
  rw [eq]
  exact le.trans (up.trans (Nat.le_add_left ..))

/-- This is still the ordinary target. Successes of this finite
test may be removed from the collection left by the previous screens. -/
theorem remaining (depth window : ℕ → ℕ) {ι : Type} {r R : ι → ℕ}
    (lines : ∀ i, LongReturn.Line (r i) (R i)) :
    CollatzTarget ↔ ∀ n, Survives (depth n) (window n) n →
      (∀ i, ¬(lines i).accepts n) → ¬catches n →
      ∃ k, pick (Cluster.Repeated.arrival (k+1) n)<n := by
  constructor
  · intro all n live miss _
    exact (LongReturn.remaining depth window lines).mp all n live miss
  intro after
  apply LeastUnitFailure.iff_none.mpr
  intro n fail
  obtain ⟨q,same,pass,yes,no⟩ := Exit.obstruction fail
  have stuck : ¬APath.Ever q := by
    rintro ⟨d,less⟩
    rw [(TwoEarlier.keeps fail same pass yes no 0 d).2] at less
    omega
  have old : Survives (depth n) (window n) n :=
    ⟨q,same,picked fail same pass yes no _,stuck,
      fun i _ => ShortReturn.forbidden (i:=i) fail rfl,Mirror.excludes fail⟩
  obtain ⟨k,lt⟩ := after n old (fun i => (lines i).excludes fail) (fun h => rules_out h fail)
  obtain ⟨_,unit,_,_,hit⟩ := compare fail.unit (k+1)
  exact fail.no_meeting lt unit ⟨_,_,hit⟩

end CollatzMarks.Alternates
