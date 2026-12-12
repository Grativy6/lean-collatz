import CollatzMarks.APath.FirstGain

/-! The congruences on the late price and on the initial screen can
be imposed independently, with convergence supplied by a separate
arithmetic progression theorem. -/
namespace CollatzMarks.APath
open Receiver Cluster
open private shift_multiple from CollatzMarks.DeepAncestors

private theorem congruence {e m : ℕ} (cop : Nat.Coprime e m) (pos : 0<m) (x y : ℕ) :
    ∃ t, x+e*t ≡ y [MOD m] := by
  obtain ⟨t,yes⟩ := shift_multiple cop pos (x+(m*y-y))
  refine ⟨t,Nat.ModEq.add_right_cancel' (m*y-y) ?_⟩
  rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ pos),Nat.add_right_comm]
  exact (Nat.modEq_zero_iff_dvd.mpr yes).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m y)).symm

theorem choose (k l z r b B : ℕ) (pos : 0<b) :
    ∃ n>B, n ≡ b [MOD 2^r] ∧ Aligned k l z n ∧ ReachesOne n := by
  let j := 3*k+l
  let e := 128^k*101*2^r
  have cop : Nat.Coprime e (3^j) :=
    (((by decide : Nat.Coprime 128 3).pow_left k).mul_left
      (by decide : Nat.Coprime 101 3) |>.mul_left ((by decide : Nat.Coprime 2 3).pow_left r)).pow_right _
  obtain ⟨v,h⟩ := congruence cop (by positivity) (128^k*key b) (27^k*key z)
  let a := b+2^r*v
  have eq : 128^k*key a=128^k*key b+e*v := by
    rw [show key a=key b+101*2^r*v by
      unfold key a;rw [Nat.mul_add,←Nat.mul_assoc];omega]
    unfold e;ring
  rw [←eq] at h
  obtain ⟨u,large,done⟩ := Progression.convergent_in_every_address r j a (B+1)
  let n := a+2^r*3^j*u
  have hi := large.trans ((Nat.le_mul_of_pos_left u (by positivity : 0<2^r*3^j)).trans
    (Nat.le_add_left _ a))
  have align : 128^k*key n=128^k*key a+3^j*(128^k*101*2^r*u) := by
    have ha : 0<a := by unfold a;omega
    rw [show key n=key a+101*(2^r*3^j)*u by
      unfold key n;rw [Nat.mul_add,←Nat.mul_assoc];omega]
    ring
  refine ⟨n,hi,?_,?_,done⟩
  · rw [show n=b+2^r*(v+3^j*u) by unfold n a;ring]
    exact Nat.add_mul_mod_self_left _ _ _
  · change 128^k*key n ≡ 27^k*key z [MOD 3^j]
    rw [align]
    exact (show 128^k*key a+3^j*(128^k*101*2^r*u) ≡ 128^k*key a [MOD 3^j]
      from Nat.add_mul_mod_self_left _ _ _).trans h

/-- Impose any desired finite number of the low binary digits of
a reference that passes the ordinary screen. -/
theorem place {b d : ℕ} (bits : b%4096=3175) (ok : Guards.read 8 b d ≠ Guards.Mode.out)
    (a k c B : ℕ) (pos : 0<k) :
    ∃ q, B<Exit.start q ∧ Cluster.retained d q ∧ ¬Wide.entered q ∧
      ReachesOne (Exit.start q) ∧ FirstGain q (Exit.start q) k c ∧
      Exit.start q ≡ b [MOD 2^a] ∧ 3^(3*k+1) ∣ key (Exit.start q) := by
  obtain ⟨n,large,share,align,done⟩ :=
    choose k (width k c) (targetRow k c) (d+12+a) b (B+4478976) (by omega)
  have tail : n%4096=3175 := (show n%4096=b%4096 from
    share.of_dvd (show 2^12 ∣ 2^(d+12+a) from pow_dvd_pow 2 (by omega))).trans bits
  have live : Guards.read 8 n d ≠ Guards.Mode.out := by
    rw [Guards.read_equal 8 (share.of_dvd (pow_dvd_pow 2 (by omega : d≤d+12+a)))]
    exact ok
  obtain ⟨q,e,t,stop,hit⟩ := residue pos (by omega) tail live align
  have shareKey := shared align (target_lane k c) (by unfold width;omega)
  exact ⟨q,by rw [e];exact ⟨by omega,t,stop,done,hit,share.of_dvd (pow_dvd_pow 2 (by omega)),shareKey⟩⟩

theorem seed (d : ℕ) : ∃ b, b%4096=3175 ∧ Guards.read 8 b d ≠ Guards.Mode.out := by
  obtain ⟨v,_,_,prior,_⟩ := TwoEarlier.every_depth d 0
  have f := (Cluster.both prior).2.1.1.1.2.2.2.2
  refine ⟨TwoEarlier.start v,by norm_num [TwoEarlier.start];omega,?_⟩
  simpa [Exit.start,Origin.unique (TwoEarlier.source v)] using f

/-- The first improvement can occur at any specified depth k+1
starting at two. The two search bounds d and k serve different roles. -/
theorem any_depth (d k c B : ℕ) (pos : 0<k) :
    ∃ q, B<Exit.start q ∧ Cluster.retained d q ∧ ¬Wide.entered q ∧
      ReachesOne (Exit.start q) ∧
      (∀ j≤k, read q 0 j=Exit.start q) ∧
      5^c*(read q 0 (k+1)+1)<Exit.start q := by
  obtain ⟨b,bits,ok⟩ := seed d
  obtain ⟨q,hi,live,stop,yes,h,_⟩ := place bits ok 0 k c B pos
  exact ⟨q,hi,live,stop,yes,h⟩

end CollatzMarks.APath
