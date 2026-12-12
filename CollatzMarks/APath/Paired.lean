import CollatzMarks.APath.Closed

/-! No pair of finite low-digit readings determines whether the
six-family inverse search will ever decrease the initial price. -/
namespace CollatzMarks.APath
open Receiver Cluster

def Ever (q : ℕ) := ∃ d, read q 0 d < Exit.start q

theorem no_hit {b d : ℕ} (bits : b%4096=3175) (live : Guards.read 8 b d≠Guards.Mode.out)
    (a k B : ℕ) (long : 3≤k) :
    ∃ q, B<Exit.start q ∧ Cluster.retained d q ∧ ¬Wide.entered q ∧ ReachesOne (Exit.start q) ∧
      (∀ j, read q 0 j=Exit.start q) ∧ Exit.start q ≡ b [MOD 2^a] ∧
      3^(3*k+1)∣key (Exit.start q) ∧ Aligned k 2 7 (Exit.start q) ∧ Exit.start q%8=7 := by
  obtain ⟨n,large,share,align,done⟩ :=
    choose k 2 7 (d+12+a) b (B+4478976) (by omega)
  have tail : n%4096=3175 := (show n%4096=b%4096 from
    share.of_dvd (show 2^12 ∣ 2^(d+12+a) from pow_dvd_pow 2 (by omega))).trans bits
  have eighth : n%8=7 := by rw [←Nat.mod_mod_of_dvd n (by decide : 8∣4096),tail]
  have ok : Guards.read 8 n d≠Guards.Mode.out := by
    rw [Guards.read_equal 8 (share.of_dvd (pow_dvd_pow 2 (by omega : d≤d+12+a)))]
    exact live
  have div := shared align (by decide) (by decide)
  have mod : 6561∣key n := (pow_dvd_pow 3 (by omega : 8≤3*k+1)).trans div
  have tr : n%6561=1819 := by unfold key at mod;omega
  obtain ⟨q,same,t,out,src⟩ := admission (by omega) tail ok (.inr (.inr tr))
  refine ⟨q,?_⟩
  rw [same]
  exact ⟨by omega,t,out,done,APath.unchanged src eighth align,
    share.of_dvd (pow_dvd_pow 2 (by omega)),div,align,eighth⟩

private theorem together {n m i : ℕ} (hn : 0<n) (hm : 0<m)
    (a : 3^i∣key n) (b : 3^i∣key m) : n≡m [MOD 3^i] := by
  have eq := ((Nat.modEq_zero_iff_dvd.mpr a).trans (Nat.modEq_zero_iff_dvd.mpr b).symm).add_right 11
  rw [show key n+11=101*n by unfold key;omega,
    show key m+11=101*m by unfold key;omega] at eq
  exact eq.cancel_left_of_coprime (((by decide : Nat.Coprime 3 101).pow_left i).gcd_eq_one)

/-- The two starts may be chosen arbitrarily large, both convergent,
both outside the six forward entries, and sharing any finite binary
window. One has an arbitrarily large late saving. The other has none. -/
theorem paired (d a k c B : ℕ) (long : 3≤k) :
    ∃ q p, B<Exit.start q ∧ B<Exit.start p ∧
      Cluster.retained d q ∧ Cluster.retained d p ∧ ¬Wide.entered q ∧ ¬Wide.entered p ∧
      ReachesOne (Exit.start q) ∧ ReachesOne (Exit.start p) ∧
      Exit.start q ≡ Exit.start p [MOD 2^a] ∧
      Exit.start q ≡ Exit.start p [MOD 3^(3*k+1)] ∧
      FirstGain q (Exit.start q) k c ∧ (∀ j, read p 0 j=Exit.start p) ∧
      Aligned k 2 7 (Exit.start p) ∧ Exit.start p%8=7 := by
  obtain ⟨b,bits,ok⟩ := seed d
  obtain ⟨q,hi,pq,sq,cq,g,eq,u⟩ := place bits ok a k c B (by omega)
  obtain ⟨p,lo,pp,sp,cp,f,ep,v,align⟩ := no_hit bits ok a k B long
  exact ⟨q,p,hi,lo,pq,pp,sq,sp,cq,cp,eq.trans ep.symm,together (by omega) (by omega) u v,g,f,align⟩

theorem indistinguishable (d a t B : ℕ) :
    ∃ q p, B<Exit.start q ∧ B<Exit.start p ∧
      Cluster.retained d q ∧ Cluster.retained d p ∧
      ReachesOne (Exit.start q) ∧ ReachesOne (Exit.start p) ∧
      Exit.start q ≡ Exit.start p [MOD 2^a] ∧
      Exit.start q ≡ Exit.start p [MOD 3^t] ∧ Ever q ∧ ¬Ever p := by
  obtain ⟨q,p,hi,lo,l,r,_,_,cq,cp,s,e,⟨_,gain⟩,no,_⟩ :=
    paired d a (t+3) 0 B (by omega)
  refine ⟨q,p,hi,lo,l,r,cq,cp,s,e.of_dvd (pow_dvd_pow 3 (by omega)),⟨t+3+1,?_⟩,?_⟩
  · rw [pow_zero,one_mul] at gain;omega
  · rintro ⟨j,h⟩
    rw [no] at h
    omega

/-- The all-depth survivor question still has actual inputs.
It suffices to settle the ordinary transfer only there. -/
theorem terminal (depth : ℕ → ℕ) :
    CollatzTarget ↔ ∀ q, Cluster.retained (depth q) q → ¬Ever q →
      ReachesOne (Roll.right q) → ReachesOne (Roll.left q) := by
  constructor
  · exact fun all q _ _ _ => all _ (by unfold Roll.left;omega)
  · intro h
    apply LeastUnitFailure.iff_none.mpr
    intro n fail
    obtain ⟨q,same,pass,yes,no⟩ := Exit.obstruction fail
    apply no
    apply h q (Cluster.picked fail same pass yes no _) _ yes
    rintro ⟨d,less⟩
    have e := (TwoEarlier.keeps fail same pass yes no 0 d).2
    rw [e] at less
    omega

end CollatzMarks.APath
