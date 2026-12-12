import CollatzMarks.OneOdd

/-! At the same observation time the uncovered fraction gets smaller,
but the number of misses can grow even with a growing odd budget. -/

namespace CollatzMarks.Reverse.Prices

open Thin OneOdd Finset
open private choose_bits first_in_block from CollatzMarks.OneOdd
open private shift_multiple from CollatzMarks.DeepAncestors

/-- Count an ordinary visit to one as a success too. The companion clock
is unrestricted, apart from the indicated number of odd updates. -/
def Success (n H C : ℕ) : Prop :=
  ∃ i ≤ H, (collatzStep^[i]) n=1 ∨ ∃ p<n, p%12=5 ∧
    ∃ j, (collatzStep^[i]) n=(collatzStep^[j]) p ∧ oddMoves p j ≤ C

noncomputable def misses (B b C : ℕ) : Finset ℕ := by
  classical
  exact (range (width b)).filter fun t => ¬Success (home (B+t)) (horizon b) C

/-- The two independent digit demands can be imposed on one class. -/
private theorem choose_both (d e : ℕ) :
    ∃ a < 2^d*3^e, ∀ u : ℕ, let k := a+2^d*3^e*u
      (2^d ∣ 346+6561*k) ∧ (3^e ∣ 27+512*k) := by
  obtain ⟨c,hc,v,hv⟩ := choose_bits d
  let X := 2^d
  let M := 3^e
  have pos : 0<M := Nat.pow_pos (by decide)
  have co : Nat.Coprime (512*X) M := by
    exact Nat.Coprime.mul_left ((by decide : Nat.Coprime 512 3).pow_right _)
      (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _)
  obtain ⟨w,hw⟩ := shift_multiple co pos (27+512*c)
  let a := c+X*(w%M)
  have bound : a<X*M := calc
    _ < X*(w%M+1) := by rw [Nat.mul_succ];dsimp [a,X];omega
    _ ≤ _ := Nat.mul_le_mul_left X (Nat.mod_lt _ pos)
  refine ⟨a,bound,?_⟩
  intro u
  let t := w%M+M*u
  have eq : a+2^d*3^e*u=c+X*t := by dsimp [a,t,M,X];ring
  dsimp only
  rw [eq]
  constructor
  · refine ⟨v+6561*t,?_⟩
    change 346+6561*(c+X*t)=X*(v+6561*t)
    rw [Nat.mul_add X v]
    dsimp [X]
    rw [←hv];ring
  · have he : t ≡ w [MOD M] := by
      change (w%M+M*u)%M=w%M
      rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
    rw [show 27+512*(c+X*t)=27+512*c+512*X*t by ring]
    exact Nat.modEq_zero_iff_dvd.mp (((he.mul_left (512*X)).add_left (27+512*c)).trans
      (Nat.modEq_zero_iff_dvd.mpr hw))

/-- One full arithmetic progression resists the specified budget. -/
theorem resistant (b C : ℕ) :
    ∃ a < 2^(154+26*b)*3^(C-9), ∀ u : ℕ,
      ¬Success (home (a+2^(154+26*b)*3^(C-9)*u)) (horizon b) C := by
  let d := 154+26*b
  let e := C-9
  obtain ⟨a,ha,all⟩ := choose_both d e
  refine ⟨a,ha,?_⟩
  intro u
  let k := a+2^d*3^e*u
  let q := 2187+41472*k
  let R := d+8
  obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := all u
  change 346+6561*k=2^d*v at hv
  change 27+512*k=3^e*w at hw
  have hn : home k=5+108*q := by dsimp [home,q];ring
  have tern : 3^(4+e) ∣ q := by
    refine ⟨w,?_⟩
    rw [pow_add,Nat.mul_assoc,←hw]
    dsimp [q];ring
  have phase : 5+81*q=2^(R+1)*v := by
    rw [show R+1=9+d by dsimp [R];omega,pow_add,Nat.mul_assoc,←hv]
    dsimp [q];ring
  have pos : 0<v := by
    by_contra! h
    rw [show v=0 by omega,Nat.mul_zero] at phase
    omega
  have run := ones_run R v pos
  rw [←phase,show 5+81*q-1=4+81*q by omega] at run
  change ¬ Success (home k) (horizon b) C
  rw [hn]
  rintro ⟨t,ht,arrive⟩
  have endTime : t ≤ 3+2*R := by dsimp [horizon,blocks,R,d] at *;omega
  have hq : 0<q := by dsimp [q];omega
  rcases arrive with hit|⟨p,hp,hf,j,tie,cost⟩
  · have bad := price_through_rise tern run endTime (by omega : 5<5+108*q) (by decide)
      (hit.trans (by decide : 1=(collatzStep^[5]) 5))
    have : oddMoves 5 5=1 := by decide
    omega
  · have money := price_through_rise tern run endTime hp hf tie
    dsimp [e] at money
    omega

/-- Count the resistant rows in any translated block, including blocks
which do not start at a multiple of the new ternary period. -/
theorem missed_lower (B b C : ℕ) : 2^(38+6*b)/3^(C-9) ≤ (misses B b C).card := by
  classical
  let D := 2^(154+26*b)
  let Q := 2^(38+6*b)
  let M := 3^(C-9)
  have prod : D*Q=width b := by
    unfold D Q width blocks
    rw [←pow_add]
    congr 1
    omega
  have room : D*M*(Q/M) ≤ width b := by
    rw [←prod,Nat.mul_assoc]
    exact Nat.mul_le_mul_left D (Nat.mul_div_le Q M)
  obtain ⟨a,ha,all⟩ := resistant b C
  obtain ⟨u,lo,hi⟩ := first_in_block ha B
  let r := a+D*M*u-B
  have eq : B+r=a+D*M*u := Nat.add_sub_of_le lo
  have small : r<D*M := by change a+D*M*u<B+D*M at hi;omega
  change Q/M ≤ (misses B b C).card
  rw [← Finset.card_range (Q/M)]
  apply Finset.card_le_card_of_injOn (fun j => r+D*M*j)
  · intro j hj
    have jlt : j<Q/M := Finset.mem_range.mp hj
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      have le := (Nat.mul_le_mul_left (D*M) jlt).trans room
      rw [Nat.mul_succ] at le
      change r+D*M*j < width b
      omega
    · rw [show B+(r+D*M*j)=a+D*M*(u+j) by rw [← Nat.add_assoc,eq];ring]
      exact all (u+j)
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide : 0<3)))
      (Nat.add_left_cancel h)

theorem follows_one {C : ℕ} (pos : 0<C) (B b : ℕ) : misses B b C ⊆ missed B b := by
  classical
  intro x hx
  obtain ⟨lt,fail⟩ := Finset.mem_filter.mp (show x ∈ misses B b C from hx)
  apply Finset.mem_filter.mpr
  refine ⟨lt,?_⟩
  rintro ⟨p,i,j,hf,hp,hi,_,step,tie⟩
  exact fail ⟨i,hi,.inr ⟨p,by omega,hf,j,tie,by omega⟩⟩

theorem both_bounds {C : ℕ} (pos : 0<C) (B b : ℕ) :
    2^(38+6*b)/3^(C-9) ≤ (misses B b C).card ∧ 2^b*(misses B b C).card < width b :=
  ⟨missed_lower B b C, (Nat.mul_le_mul_left _
    (Finset.card_le_card (follows_one pos B b))).trans_lt (sandwich B b).2.2⟩

/-- With a linearly growing price the count of actual misses grows at least
exponentially, while its share in the block tends to zero. -/
theorem growing_budget (B b : ℕ) :
    let K := (misses B b (9+3*b)).card
    2^(38+b) ≤ K ∧ 2^b*K < width b := by
  obtain ⟨low,high⟩ := both_bounds (C:=9+3*b) (by omega) B b
  refine ⟨le_trans ?_ low,high⟩
  rw [Nat.add_sub_cancel_left]
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<3))).mpr
  calc
    _ = 2^(38+b)*(3^3)^b := by rw [pow_mul]
    _ ≤ 2^(38+b)*(2^5)^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [←pow_mul,←pow_add]; congr 1; omega

theorem at_fifty_one (B : ℕ) :
    2 ≤ (misses B 5 51).card ∧ 44074*(misses B 5 51).card < 2^352 := by
  refine ⟨le_trans (by decide +kernel : 2 ≤ 2^(38+6*5)/3^(51-9)) (missed_lower B 5 51),?_⟩
  exact (Nat.mul_le_mul_left 44074
    (Finset.card_le_card (follows_one (by decide : 0<51) B 5))).trans_lt (block_352 B).2.2

set_option exponentiation.threshold 400 in
/-- A uniform extraction for the entire surviving grid beyond the
checked interval. The output spells out the numerical saving and clocks. -/
theorem low_to_companion {a k : ℕ} (above : 0 < k)
    (candidate : Refined.Candidate (start a k))
    (out : k % 2^352 ∉ remaining a 44) :
    ∃ p i j : ℕ, p%12=5 ∧ 3*p<2*(start a k) ∧ i ≤ 587 ∧ j ≤ 8 ∧
      oddMoves p j=1 ∧ (collatzStep^[i]) (start a k)=(collatzStep^[j]) p := by
  have ht : TernaryCandidate (start a k%2187) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp candidate.2).1
  have mark := ((ternary_period _).mp ht).1
  exact outside_cheap_at (a:=a) (k:=k) (b:=5)
    (by unfold start; omega) (by omega) out

/-- The protected class has a direct ancestor subprogression of its own.
It defeats a proposed budget even when a more expensive direct path exists. -/
theorem direct_but_costly (H C B : ℕ) :
    ∃ a s, a ≥ B ∧ 0<s ∧ ∀ u : ℕ,
      HasAncestor (home (a+s*u)) ∧ ¬Success (home (a+s*u)) H C := by
  let D := 2^(154+26*H)*3^(C-9)
  have pos : 0<D := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
  obtain ⟨c,_,hard⟩ := resistant H C
  obtain ⟨k,r,ok⟩ := inside_every_progression (c+D*B) pos
  refine ⟨c+D*B+D*k,D*3^r,?_,Nat.mul_pos pos (Nat.pow_pos (by decide)),?_⟩
  · have := Nat.le_mul_of_pos_left B pos
    omega
  intro u
  constructor
  · rw [show c+D*B+D*k+D*3^r*u=c+D*B+D*(k+3^r*u) by ring]
    exact ok u
  · rw [show c+D*B+D*k+D*3^r*u=c+D*(B+k+3^r*u) by ring]
    rintro ⟨i,hi,visit⟩
    exact hard (B+k+3^r*u) ⟨i,hi.trans (by unfold horizon blocks;omega),visit⟩

end CollatzMarks.Reverse.Prices
