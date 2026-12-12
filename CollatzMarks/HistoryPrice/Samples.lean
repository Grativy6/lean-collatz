import CollatzMarks.HistoryPrice.Period
import CollatzMarks.HistoryPrice.EarlierDepth

/-! Fix any finite depth of the existing screen. There are still
convergent inputs at which either last digit can matter. -/
namespace CollatzMarks.Receiver
open Cluster
open private profile_end profile_shift from CollatzMarks.Window
open private shift_multiple from CollatzMarks.DeepAncestors
open private extend odd_segment from CollatzMarks.HistoryPrice.EarlierDepth

private theorem accepted {n d : ℕ} (size : 4478976<n) (bits : n%2048=27)
    (trits : n%6561=4735 ∨ n%6561=5374) (live : Guards.read 8 n d≠Guards.Mode.out) :
    ∃ q, Exit.start q=n ∧ Cluster.retained d q := by
  let q := n/16
  have eq : n=16*q+11 := by unfold q;omega
  have tail : q%128=1 := by omega
  have src : Origin.Source q n 0 := by
    refine ⟨.inl (by omega),4*q+3,by ring,by omega⟩
  have st : Exit.start q=n := by simp [Exit.start,Origin.unique src]
  have ex : Exit.excess q=0 := by simp [Exit.excess,Origin.unique src]
  have active : PairGate.active q := by
    rw [PairGate.active_period]
    rcases trits with l|r
    · rw [show q%10368=1409 by omega];decide
    · rw [show q%10368=9473 by omega];decide
  have no : ¬Wide.entered q := by unfold Wide.entered;omega
  have pass : Exit.Pass d q := by
    rw [Exit.Pass,st,ex]
    refine ⟨active,size,?_,?_,live⟩
    · unfold Trade.hold;omega
    · rw [←Nat.mod_mod_of_dvd n (by decide : 27∣6561)]
      rcases trits with l|r
      · rw [l];decide
      · rw [r];decide
  have blocked : ¬LateSwap.Scheduled q := by
    rintro ⟨k,u,_,h⟩
    have even : 2 ∣ 55*q+36 := h.symm ▸
      (show 2 ∣ 2^(6*k+5)*u from dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    omega
  refine ⟨q,st,⟨⟨⟨pass,?_⟩,?_,?_,blocked⟩,?_,?_⟩,⟨active,fun h => (no h).elim⟩,?_⟩
  · rw [st,←TernaryPrice.extra_mod]
    rcases trits with l|r
    · rw [l];decide +kernel
    · rw [r];decide +kernel
  · unfold Rewind.unresolved;omega
  · unfold Front.test;omega
  · rw [st,←ShiftPrice.cut_mod]
    unfold ShiftPrice.cut ShiftPrice.mirror4 ShiftPrice.mirror6
    rcases trits with l|r
    · rw [l];decide
    · rw [r];decide
  · omega
  · unfold enough;omega

/-- Binary prefix shared by both controls, with an arbitrary
extension by odd steps after the first eleven shortcuts. -/
theorem binary_input (d : ℕ) : ∃ b, b%2048=27 ∧ Guards.read 8 b d≠Guards.Mode.out := by
  obtain ⟨v,h⟩ := shift_multiple (c:=3^8) (m:=2^d)
    (((by decide : Nat.Coprime 3 2).pow_left 8).pow_right d) (Nat.two_pow_pos _) 92
  let b := 2^11*v+27
  have bit : b%2048=27 := by unfold b;norm_num
  refine ⟨b,bit,?_⟩
  have ok : Guards.read 8 b 11≠Guards.Mode.out := by
    rw [Guards.read_equal 8 (show b ≡ 27 [MOD 2^11] from bit)]
    decide +kernel
  have affine : (shortcut^[11]) b+1=92+3^8*v := by
    rw [←profile_end,show b=2^11*v+27 by rfl,profile_shift,
      show shortcutProfile 11 27=(8,91) by decide +kernel]
    ring
  rw [←affine] at h
  exact Guards.previous_live (Nat.le_add_right d 11) (extend (by decide) ok (odd_segment h))

/-- Additional low bits of either kind can be prescribed. No
assumption of universal convergence enters the construction. -/
theorem sample {b n d : ℕ} (bits : b%2048=27) (live : Guards.read 8 b d≠Guards.Mode.out)
    (trits : n%6561=4735 ∨ n%6561=5374) (a t B : ℕ) :
    ∃ q, Cluster.retained d q ∧ B<Exit.start q ∧ ReachesOne (Exit.start q) ∧
      Exit.start q ≡ b [MOD 2^a] ∧ Exit.start q ≡ n [MOD 3^t] ∧ Exit.start q%2048=27 := by
  let h := a+d+11
  let j := t+8
  let z := Nat.chineseRemainder (((by decide : Nat.Coprime 2 3).pow_left h).pow_right j) b n
  obtain ⟨r,high,yes⟩ := Progression.convergent_in_every_address h j z.val (B+4478977)
  let x := z.val+2^h*3^j*r
  have hx : x≡b [MOD 2^h] ∧ x≡n [MOD 3^j] := by
    have zero (m : ℕ) (l : m ∣ 2^h*3^j) : x≡z.val [MOD m] := by
      simpa only [Nat.add_zero] using
        (Nat.ModEq.refl z.val).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left l r))
    exact ⟨(zero _ (dvd_mul_right _ _)).trans z.property.1,
      (zero _ (dvd_mul_left _ _)).trans z.property.2⟩
  have large := high.trans ((Nat.le_mul_of_pos_left r (Nat.mul_pos (Nat.two_pow_pos h)
    (by positivity : 0<3^j))).trans (Nat.le_add_left _ z.val))
  have mod : x%2048=27 := (show x%2048=b%2048 from
    hx.1.of_dvd (show 2^11∣2^h from pow_dvd_pow 2 (by unfold h;omega))).trans bits
  have mod3 : x%6561=n%6561 := hx.2.of_dvd (show 3^8∣3^j from pow_dvd_pow 3 (by unfold j;omega))
  have valid : Guards.read 8 x d≠Guards.Mode.out := by
    rw [Guards.read_equal 8 (hx.1.of_dvd (pow_dvd_pow 2 (by unfold h;omega : d≤h)))]
    exact live
  have ge : B+4478977≤x := large
  obtain ⟨q,same,ok⟩ := accepted (n:=x) (by omega) mod (by rw [mod3];exact trits) valid
  refine ⟨q,ok,?_⟩
  rw [same]
  exact ⟨by omega,yes,hx.1.of_dvd (pow_dvd_pow 2 (by unfold h;omega)),
    hx.2.of_dvd (pow_dvd_pow 3 (by unfold j;omega)),mod⟩

end CollatzMarks.Receiver
