import CollatzMarks.APath.Certificate

/-! The distinction between no saving yet and no saving at any depth
is observable from the data outside a finite summary. -/
namespace CollatzMarks.APath
open Wide Receiver Origin Cluster
open private end_mod from CollatzMarks.APath.Closed

theorem stops {n q r k : ℕ} (src : Source q n r) (bits : n%8=7)
    (pos : 0<k) (align : Aligned k 2 7 n) : Ends n := by
  have div := shared align (by decide) (by decide)
  obtain ⟨_,m,_,_,_,lo,_,eq,_⟩ := block src bits div
  have lane := end_mod align eq lo
  have size : length n=k := by
    have a := (length_iff (by omega) pos).mpr div
    apply le_antisymm _ a
    by_contra! late
    have dv := (length_iff (by omega) (by omega : 0<k+1)).mp late
    have enough := (pow_dvd_pow 3 (by omega : 3*k+2≤3*(k+1)+1)).trans dv
    have extra : 27^k*9∣27^k*key m := by
      rw [eq,shift,show (9:ℕ)=3^2 by decide,←pow_add]
      exact dvd_mul_of_dvd_right enough _
    have : 9∣key m := Nat.dvd_of_mul_dvd_mul_left (by positivity) extra
    unfold key at this
    omega
  refine ⟨bits,?_⟩
  rw [size,endSource,←eq,Nat.mul_div_cancel_left _ (by positivity)]
  unfold key
  omega

theorem marker {q d k c : ℕ} (ok : Cluster.retained d q)
    (early : FirstGain q (Exit.start q) k c) :
    (∀ j≤k, verify (Exit.start q) q j=none) ∧
      verify (Exit.start q) q (k+1)=some true := by
  have src := (exact_source ..).mp (Exit.read_source (Cluster.both ok).2.1.1.1)
  have h := (Nat.le_mul_of_pos_left _ (show 0<5^c by positivity)).trans_lt early.2
  have notEnds : ¬Ends (Exit.start q) := by
    intro done
    rw [ends src done] at h
    omega
  constructor
  · intro j le
    rw [verify,if_neg notEnds,APath.exact src,early.1 _ le,if_neg (Nat.lt_irrefl _)]
  · rw [verify,if_neg notEnds,APath.exact src,if_pos (by omega)]

/-- The two outcomes can be distinguished immediately using the
arithmetic certificate on one side, while identical earlier price
comparisons still give no such answer on the other. -/
theorem controls (d a k c B : ℕ) (long : 3≤k) :
    ∃ q p, B<Exit.start q ∧ B<Exit.start p ∧
      Cluster.retained d q ∧ Cluster.retained d p ∧
      ReachesOne (Exit.start q) ∧ ReachesOne (Exit.start p) ∧
      Exit.start q ≡ Exit.start p [MOD 2^a] ∧
      Exit.start q ≡ Exit.start p [MOD 3^(3*k+1)] ∧
      FirstGain q (Exit.start q) k c ∧
      (∀ j≤k, verify (Exit.start q) q j=none) ∧
      verify (Exit.start q) q (k+1)=some true ∧
      (∀ j, verify (Exit.start p) p j=some false) := by
  obtain ⟨q,p,hi,lo,l,r,_,_,cq,cp,s,e,g,_,align,low⟩ := paired d a k c B long
  have src := (exact_source ..).mp (Exit.read_source (Cluster.both r).2.1.1.1)
  have done := stops src low (by omega) align
  obtain ⟨empty,improve⟩ := marker l g
  exact ⟨q,p,hi,lo,l,r,cq,cp,s,e,g,empty,improve,fun j => by rw [verify,if_pos done]⟩

end CollatzMarks.APath
