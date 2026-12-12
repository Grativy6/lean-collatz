import CollatzMarks.APath.Drop

/-! A fixed number of earlier swaps may return no change. The next
swap can then give a saving by an arbitrarily large factor. -/
namespace CollatzMarks.APath
open Origin Wide Receiver

def FirstGain (q n k c : ℕ) :=
  (∀ j≤k, read q 0 j=n) ∧ 5^c*(read q 0 (k+1)+1)<n

theorem force {q n r k c : ℕ} (src : Source q n r) (bits : n%8=7)
    (align : Aligned k (width k c) (targetRow k c) n) : FirstGain q n k c := by
  obtain ⟨kept,w,m,u,b,h,p,orig,y,same,hi⟩ :=
    segment src bits align (target_lane ..) (by unfold width;omega)
  obtain ⟨lane,bargain⟩ := final_drop (by omega : 0<n) y same hi
  obtain ⟨a,t,edge⟩ := a_edge orig y lane
  have item : priceAt (0+(k+1)) (parent m) ∈ offers q 0 (k+1) :=
    (options ..).mpr ⟨_,le_rfl,_,_,_,.step edge p,rfl⟩
  have le := cheapest_offer item
  rw [last_price y lane] at le
  refine ⟨fun j small => same_price src ?_,?_⟩
  · exact fun i gt up => kept i gt (up.trans small)
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)) bargain

private theorem unscale {a n x : ℕ} (cop : Nat.gcd 6561 a=1)
    (pos : 0<n) (tiny : 0<x) (sz : x<6561) (h : a*key n ≡ a*key x [MOD 6561]) :
    n%6561=x := by
  have e := (h.cancel_left_of_coprime cop).add_right 11
  rw [show key n+11=101*n by unfold key;omega,show key x+11=101*x by unfold key;omega] at e
  have same := e.cancel_left_of_coprime (by decide)
  rw [Nat.ModEq,Nat.mod_eq_of_lt sz] at same
  exact same

/-- The first three cases use fixed suffixes of the low ternary
digits. Beyond these, the same earlier test inputs repeat. -/
theorem admissible_trits {k c n : ℕ} (positive : 0<k) (hi : 0<n)
    (align : Aligned k (width k c) (targetRow k c) n) :
    n%6561=4735 ∨ n%6561=4006 ∨ n%6561=1819 := by
  have aff := target_eq k c
  have lo := target_lane k c
  have raw : 6561 ∣ 3^width k c := pow_dvd_pow 3 (show 8≤width k c by unfold width;omega)
  have small := align.of_dvd (pow_dvd_pow 3 (by unfold width;omega : 8≤3*k+width k c))
  have pow := shared align lo (by unfold width;omega)
  by_cases big : 3≤k
  · have hit : 6561 ∣ key n := (pow_dvd_pow 3 (by omega : 8≤3*k+1)).trans pow
    unfold key at hit
    omega
  rw [Nat.ModEq,show (3:ℕ)^8=6561 by decide] at small
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
  · have tc : targetRow 1 c%243=91 := by
      rw [show factor 1=8 by decide] at aff
      omega
    have rem : 27*key (targetRow 1 c)%6561=27*key 91%6561 := by unfold key;omega
    rw [pow_one,pow_one,rem] at small
    left
    apply unscale (a:=128) (by decide) hi (by decide) (by decide)
    rw [Nat.ModEq,small]
    decide
  · have tc : targetRow 2 c%9=4 := by
      rw [show factor 2=2 by decide] at aff
      omega
    have rem : 27^2*key (targetRow 2 c)%6561=27^2*key 4%6561 := by norm_num [key];omega
    rw [rem] at small
    right;left
    apply unscale (a:=128^2) (by decide) hi (by decide) (by decide)
    rw [Nat.ModEq,small]
    decide

private theorem class_mod (x y : ℕ) (eq : 3*x=32*y+21) (low : y%128=41) (r : x%27=10) :
    y%10368=8361 := by
  have a : y ≡ 8361 [MOD 81] := by norm_num [Nat.ModEq];omega
  have b : y ≡ 8361 [MOD 128] := low
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 81 128)).mp ⟨a,b⟩

/-- Also admit the terminal lane at 6193. It is used when a
new path joins during the run beyond the second grouped sample. -/
theorem admission_extra {d n : ℕ} (large : 4478976<n) (bits : n%4096=3175)
    (ok : Guards.read 8 n d ≠ Guards.Mode.out)
    (tr : n%6561=6193 ∨ n%6561=4735 ∨ n%6561=4006 ∨ n%6561=1819) :
    ∃ q, Exit.start q=n ∧ Cluster.retained d q ∧ ¬entered q ∧ Source q n 1 := by
  let q := (3*n-21)/32
  have link : 3*n=32*q+21 := by unfold q;omega
  have low : q%128=41 := by unfold q;omega
  have three : n%27=10 := by
    rw [←Nat.mod_mod_of_dvd n (by decide : 27∣6561)]
    rcases tr with a|a|a|a <;> rw [a]
  have src : Source q n 1 := by
    clear tr
    refine ⟨.inl (by omega),(n+1)/8,?_,?_⟩ <;> norm_num <;> omega
  have st : Exit.start q=n := by simp [Exit.start,Origin.unique src]
  have ex : Exit.excess q=1 := by simp [Exit.excess,Origin.unique src]
  have ac : PairGate.active q := by
    rw [PairGate.active_period,class_mod _ _ link low three]
    decide
  have pass : Exit.Pass d q := by
    rw [Exit.Pass,st,ex]
    refine ⟨ac,large,?_,?_,ok⟩
    · unfold Trade.hold;omega
    · rw [three];decide
  have out : ¬entered q := by unfold entered;omega
  have blocked : ¬LateSwap.Scheduled q := by
    rintro ⟨k,u,_,eq⟩
    have div : 2 ∣ 55*q+36 := eq.symm ▸
      (show 2 ∣ 2^(6*k+5)*u from dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    omega
  refine ⟨q,st,⟨⟨⟨⟨pass,?_⟩,?_,?_,blocked⟩,?_,?_⟩,⟨ac,fun h => (out h).elim⟩,?_⟩,out,src⟩
  · rw [st,←TernaryPrice.extra_mod]
    rcases tr with a|a|a|a <;> rw [a] <;> decide +kernel
  · unfold Rewind.unresolved;omega
  · unfold Front.test;omega
  · rw [st,←ShiftPrice.cut_mod]
    unfold ShiftPrice.cut ShiftPrice.mirror4 ShiftPrice.mirror6
    rcases tr with a|a|a|a <;> rw [a] <;> decide
  · omega
  · unfold Cluster.enough;omega

theorem admission {d n : ℕ} (large : 4478976<n) (bits : n%4096=3175)
    (ok : Guards.read 8 n d ≠ Guards.Mode.out)
    (tr : n%6561=4735 ∨ n%6561=4006 ∨ n%6561=1819) :
    ∃ q, Exit.start q=n ∧ Cluster.retained d q ∧ ¬entered q ∧ Source q n 1 :=
  admission_extra large bits ok (.inr tr)

theorem residue {k c d n : ℕ} (positive : 0<k) (large : 4478976<n) (bits : n%4096=3175)
    (ok : Guards.read 8 n d ≠ Guards.Mode.out)
    (align : Aligned k (width k c) (targetRow k c) n) :
    ∃ q, Exit.start q=n ∧ Cluster.retained d q ∧ ¬entered q ∧ FirstGain q n k c := by
  obtain ⟨q,st,pass,no,src⟩ :=
    admission large bits ok (admissible_trits positive (by omega) align)
  exact ⟨q,st,pass,no,APath.force src (by omega) align⟩

end CollatzMarks.APath
