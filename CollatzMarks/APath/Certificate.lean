import CollatzMarks.APath.Direct
import CollatzMarks.APath.Paired

/-! Combine the price delay with the old one-odd checkpoint bound.
The number of swaps searched and the ordinary arrival time are distinct. -/
namespace CollatzMarks.APath
open Wide Receiver Origin Cluster

theorem back_to_start {d q depth : ℕ} (ok : Cluster.retained d q)
    (gain : read q 0 depth<Exit.start q) :
    ∃ t, (collatzStep^[t]) (read q 0 depth)=Exit.start q := by
  have prev := (Cluster.both ok).2.1.1
  exact direct ((exact_source ..).mp (Exit.read_source prev.1)) (clean prev) gain

theorem earlier_five {d q depth : ℕ} (ok : Cluster.retained d q)
    (gain : 128*read q 0 depth≤3*Exit.start q) :
    ∃ p<Exit.start q, p%12=5 ∧ ∃ t, (collatzStep^[t]) p=Exit.start q := by
  have prev := (Cluster.both ok).2.1.1
  exact checkpoint ((exact_source ..).mp (Exit.read_source prev.1)) (clean prev) gain

/-- At any designated first improvement depth at least two, there
are arbitrarily large convergent examples admitting a smaller
checkpoint pointing directly to the original start. -/
theorem any_checkpoint (d k B : ℕ) (pos : 0<k) :
    ∃ q, B<Exit.start q ∧ Cluster.retained d q ∧ ¬entered q ∧
      ReachesOne (Exit.start q) ∧ FirstGain q (Exit.start q) k 3 ∧
      (∃ t, (collatzStep^[t]) (read q 0 (k+1))=Exit.start q) ∧
      (∃ p<Exit.start q, p%12=5 ∧ ∃ t, (collatzStep^[t]) p=Exit.start q) := by
  obtain ⟨q,hi,live,out,yes,low,gain⟩ := any_depth d k 3 B pos
  refine ⟨q,hi,live,out,yes,⟨low,gain⟩,back_to_start live ?_,earlier_five (depth:=k+1) live ?_⟩ <;>
    norm_num at gain <;> omega

/-- A sufficient finite certificate of no improvement in this
particular tree. At its end only A is possible, followed by no
incoming edge at the next parameter. -/
def Ends (n : ℕ) := n%8=7 ∧ endSource n (length n)%9=7
instance (n : ℕ) : Decidable (Ends n) := by unfold Ends;infer_instance

theorem ends {n q r : ℕ} (src : Source q n r) (proof : Ends n) :
    ∀ d, read q 0 d=n := by
  obtain ⟨bits,stop⟩ := proof
  have invariant : 27^(length n)*key (endSource n (length n))=128^(length n)*key n := by
    by_cases h : 0<length n
    · obtain ⟨_,m,_,_,_,lo,_,eq,_⟩ :=
        block src bits ((length_iff (by omega) h).mp le_rfl)
      rw [show endSource n (length n)=m by
        rw [endSource,←eq,Nat.mul_div_cancel_left _ (by positivity)]
        unfold key;omega]
      exact eq
    · rw [show length n=0 by omega]
      have a : endSource n 0=n := by
        simp only [endSource,pow_zero,one_mul,Nat.div_one,key]
        omega
      rw [a];simp
  have congr : key (endSource n (length n)) ≡ key 7 [MOD 9] := by
    unfold key Nat.ModEq
    omega
  apply APath.unchanged (k:=length n) src bits
  unfold Aligned
  rw [←invariant,pow_add,←shift]
  exact congr.mul_left' _

/-- The start of a certified A run has no other incoming choice.
Finishing this calculation removes the whole constant-price prefix. -/
def verify (n q d : ℕ) : Option Bool :=
  if Ends n then some false
  else if quick n q d<n then some true
  else none

theorem yes {q d : ℕ} (src : Cluster.retained d q) (budget : ℕ)
    (h : verify (Exit.start q) q budget=some true) :
    read q 0 budget<Exit.start q ∧
      ∃ t, (collatzStep^[t]) (read q 0 budget)=Exit.start q := by
  have prior := (Cluster.both src).2.1.1
  have raw := (exact_source ..).mp (Exit.read_source prior.1)
  rw [verify,APath.exact raw] at h
  have drop : read q 0 budget<Exit.start q := by split_ifs at h <;> first | assumption | contradiction
  exact ⟨drop,back_to_start src drop⟩

theorem no {q d : ℕ} (src : Cluster.retained d q) (budget : ℕ)
    (h : verify (Exit.start q) q budget=some false) :
    ∀ j, read q 0 j=Exit.start q := by
  have prior := (Cluster.both src).2.1.1
  have raw := (exact_source ..).mp (Exit.read_source prior.1)
  apply ends raw
  unfold verify at h
  split_ifs at h <;> first | assumption | contradiction

theorem open_now {n q r budget : ℕ} (src : Source q n r)
    (h : verify n q budget=none) : read q 0 budget=n := by
  rw [verify,APath.exact src] at h
  have le := (Receiver.stable src (Path.stop q) (k:=0) rfl (Nat.zero_le budget)).1
  split_ifs at h
  omega

end CollatzMarks.APath
