import CollatzMarks.Thin

/-! An effective ceiling and a simultaneous obstruction on the same grid.

The upper estimate uses the coordinator's odd-count sieve. A small state
prime to three has a checkpoint parent with a single odd update. The lower
example fixes the first one-cuts and uses the coordinator's rising price.
-/
namespace CollatzMarks.Reverse.OneOdd

open Thin Finset
open private profile_end from CollatzMarks.Window
open private odd_split first_three from CollatzMarks.RisingPrice
open private odds_next binomial_check from CollatzMarks.Thin

/-- A cheap comparison with the actual clocks exposed. -/
def Cheap (n H : ℕ) : Prop :=
  ∃ p i j : ℕ, p%12=5 ∧ 3*p<2*n ∧ i ≤ H ∧ j ≤ 8 ∧
    oddMoves p j=1 ∧ (collatzStep^[i]) n=(collatzStep^[j]) p

/-- With all costs counted after the ordinary start p, every positive
state prime to 3 has a parent costing exactly one odd update. -/
theorem parent {x : ℕ} (unit : x%3 ≠ 0) :
    ∃ p j : ℕ, p%12=5 ∧ j ≤ 8 ∧ oddMoves p j=1 ∧ (collatzStep^[j]) p=x ∧
      3*p+1 ≤ 128*x := by
  have align : ∃ e : ℕ, e ≤ 5 ∧ (2^e*x)%9=4 := by
    have residues : x%9=1 ∨ x%9=2 ∨ x%9=4 ∨ x%9=5 ∨ x%9=7 ∨ x%9=8 := by omega
    rcases residues with h|h|h|h|h|h
    · exact ⟨2,by decide,by norm_num; omega⟩
    · exact ⟨1,by decide,by norm_num; omega⟩
    · exact ⟨0,by decide,by simpa⟩
    · exact ⟨3,by decide,by norm_num; omega⟩
    · exact ⟨4,by decide,by norm_num; omega⟩
    · exact ⟨5,by decide,by norm_num; omega⟩
  obtain ⟨e,he,align⟩ := align
  let p := 5+12*((2^e*x)/9)
  have hf : p%12=5 := by unfold p;omega
  obtain ⟨step,cost,_⟩ := first_three hf
  have eq : (collatzStep^[3]) p = 2^e*x := by rw [step]; unfold p; omega
  refine ⟨p,3+e,hf,by omega,?_,?_,?_⟩
  · rw [oddMoves_add,eq,cost,oddMoves_halves]
  · rw [Nat.add_comm,Function.iterate_add_apply,eq,halve_pow]
  · have bound : 2^e*x ≤ 32*x :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) he)
    unfold p
    omega

private theorem keeps_unit {x : ℕ} (hu : x%3 ≠ 0) (t : ℕ) :
    (shortcut^[t]) x % 3 ≠ 0 := by
  induction t with
  | zero => exact hu
  | succ t ih =>
    rw [Function.iterate_succ_apply',shortcut]
    split <;> omega

private theorem small_gives_cheap {n k H : ℕ} (hu : n%3 ≠ 0)
    (budget : k+odds k n ≤ H) (small : 64*((shortcut^[k]) n) ≤ n) : Cheap n H := by
  obtain ⟨p,j,hf,hj,cost,hit,size⟩ := parent (keeps_unit hu k)
  refine ⟨p,k+odds k n,j,hf,by omega,budget,hj,cost,?_⟩
  rw [hit]
  simpa only [odds,Nat.mul_zero,Nat.zero_add,profile_end] using ordinary_profile k 0 n

/-- Above the required dip, the factor 2049/4096 controls the rounding. -/
private theorem step {x : ℕ} (hx : 2048 ≤ x+1) :
    4096*(shortcut x+1) ≤ 2049*3^(oddUpdate x)*(x+1) := by
  by_cases h : x%2=0 <;> simp [shortcut,oddUpdate,h] <;> omega

private theorem growth {n i : ℕ} (high : ∀ k ≤ i, n < 64*((shortcut^[k]) n))
    (large : 131072 ≤ n) :
    4096^i * ((shortcut^[i]) n + 1) ≤ 2049^i * 3^(odds i n) * (n+1) := by
  induction i with
  | zero => simp [odds,shortcutProfile]
  | succ i ih =>
    let x := (shortcut^[i]) n
    have h : 2048 ≤ x+1 := by
      have := high i (by omega)
      dsimp [x]
      omega
    have before := ih fun k hk => high k (by omega)
    rw [Function.iterate_succ_apply',odds_next,pow_succ,pow_succ,pow_add]
    calc
      _ = 4096^i*(4096*(shortcut x+1)) := by ring
      _ ≤ 4096^i*(2049*3^(oddUpdate x)*(x+1)) := Nat.mul_le_mul_left _ (step h)
      _ = 2049*3^(oddUpdate x)*(4096^i*((shortcut^[i]) n+1)) := by dsimp [x]; ring
      _ ≤ 2049*3^(oddUpdate x)*(2049^i*3^(odds i n)*(n+1)) :=
        Nat.mul_le_mul_left _ before
      _ = _ := by dsimp [x]; ring

private theorem margin (r : ℕ) (hr : 24 ≤ r) :
    64*2049^(11+8*r)*3^(5*r+4) < 4096^(11+8*r) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 11+8*(24+d)=203+8*d by omega,show 5*(24+d)+4=124+5*d by omega]
  calc
    _ = (64*2049^203*3^124)*(2049^8*3^5)^d := by rw [pow_add,pow_add,pow_mul,pow_mul,mul_pow];ring
    _ < 4096^203*(4096^8)^d :=
      Nat.mul_lt_mul_of_lt_of_le (by decide +kernel)
        (Nat.pow_le_pow_left (by decide) _) (Nat.pow_pos (by decide))
    _ = _ := by rw [pow_add,pow_mul]

/-- The low score gives a certified meeting with one companion odd update.
The original clock uses only the observed shortcut length and its odd count. -/
theorem cheap_of_low {n r : ℕ} (large : 131072 ≤ n) (hu : n%3 ≠ 0)
    (hr : 24 ≤ r) (low : odds (11+8*r) n < 5*r+5) :
    Cheap n (15+13*r) := by
  let D := 11+8*r
  by_contra none
  have high (k : ℕ) (hk : k ≤ D) : n < 64*((shortcut^[k]) n) := by
    have split := odd_split k (D-k) n
    rw [Nat.sub_add_cancel hk] at split
    have budget : k+odds k n ≤ 15+13*r := by
      unfold odds at *
      dsimp [D] at *
      omega
    by_contra! small
    exact none (small_gives_cheap hu budget small)
  have h := growth high large
  have last := high D le_rfl
  have bad : 4096^D*(n+1) ≤ (64*2049^D*3^(5*r+4))*(n+1) := calc
    _ ≤ 4096^D*(64*((shortcut^[D]) n+1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 64*(4096^D*((shortcut^[D]) n+1)) := by ring
    _ ≤ 64*(2049^D*3^(odds D n)*(n+1)) := Nat.mul_le_mul_left _ h
    _ ≤ 64*(2049^D*3^(5*r+4)*(n+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (show odds D n ≤ 5*r+4 by dsimp [D];omega))))
    _ = _ := by ring
  exact (not_lt_of_ge (Nat.le_of_mul_le_mul_right bad (Nat.succ_pos _))) (margin r hr)

/-- At this many forward steps the first eleven shortcuts and the extra digits
can contain at most 5r+4 odd updates on a successful score test. -/
def horizon (b : ℕ) := 15+13*blocks b
def width (b : ℕ) := 2^(8*blocks b)

/-- All lifts of each quotient residue eliminated by the score test
have a price-one comparison with the same clock and ratio bounds. -/
theorem outside_cheap_at {a b k : ℕ} (large : 131072 ≤ start a k)
    (unit : start a k % 3 ≠ 0) (out : k % width b ∉ remaining a (blocks b)) :
    Cheap (start a k) (horizon b) := by
  have low : score a (8*blocks b) k < 5*blocks b+5 := by
    rw [← score_period]
    by_contra! high
    exact out (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.mod_lt _ (Nat.two_pow_pos _)),high⟩)
  exact cheap_of_low large unit (by unfold blocks;omega) low

theorem outside_cheap {b k : ℕ} (out : k % width b ∉ remaining 236201 (blocks b)) :
    Cheap (home k) (horizon b) :=
  outside_cheap_at (by unfold start;omega) (by unfold start;omega) out

/-- One quotient residue forces a run of any requested length at the third state. -/
private theorem choose_bits (d : ℕ) :
    ∃ a < 2^d, 2^d ∣ 346+6561*a := by
  induction d with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ d ih =>
    obtain ⟨a,ha,v,hv⟩ := ih
    rw [pow_succ]
    by_cases even : v%2=0
    · refine ⟨a,by omega,v/2,?_⟩
      rw [hv,Nat.mul_assoc,show 2*(v/2)=v by omega]
    · refine ⟨a+2^d,by omega,(v+6561)/2,?_⟩
      rw [Nat.mul_assoc (2^d) 2,show 2*((v+6561)/2)=v+6561 by omega]
      rw [Nat.mul_add (2^d),←hv];ring

/-- At all observed points, exclude a visit to one and give a rising lower
bound for every smaller checkpoint, with unlimited companion time. -/
def Hard (n H : ℕ) : Prop :=
  ∀ t ≤ H, (collatzStep^[t]) n ≠ 1 ∧
    ∀ p < n, p%12=5 → ∀ j, (collatzStep^[t]) n=(collatzStep^[j]) p →
      (t-2)/2+10 ≤ oddMoves p j

theorem hard_child (b : ℕ) :
    ∃ a < 2^(154+26*b), ∀ u, Hard (home (a+2^(154+26*b)*u)) (horizon b) := by
  let d := 154+26*b
  obtain ⟨a,ha,v,hv⟩ := choose_bits d
  refine ⟨a,ha,?_⟩
  intro u
  let k := a+2^d*u
  let q := 2187+41472*k
  let R := d+8
  have base : home k=5+108*q := by dsimp [home,q];ring
  have tern : 3^4 ∣ q := ⟨27+512*k,by dsimp [q];ring⟩
  have phase : 5+81*q=2^(R+1)*(v+6561*u) := by
    calc
      _ = 512*((346+6561*a)+2^d*(6561*u)) := by dsimp [q,k];ring
      _ = _ := by rw [hv,show R+1=9+d by dsimp [R];omega,pow_add];ring
  have pos : 0<v+6561*u := by
    by_contra! h
    rw [show v+6561*u=0 by omega,Nat.mul_zero] at phase
    omega
  have run := ones_run R (v+6561*u) pos
  rw [←phase,show 5+81*q-1=4+81*q by omega] at run
  change Hard (home k) (horizon b)
  rw [base]
  intro t ht
  have endTime : t ≤ 3+2*R := by dsimp [horizon,blocks,R,d] at *;omega
  have cost (p : ℕ) (hp : p<5+108*q) (hf : p%12=5) (j : ℕ)
      (e : (collatzStep^[t]) (5+108*q)=(collatzStep^[j]) p) :
      (t-2)/2+10 ≤ oddMoves p j := by
    have := price_through_rise tern run endTime hp hf e
    omega
  refine ⟨?_,cost⟩
  intro hit
  have bad := cost 5 (by dsimp [q];omega) (by decide) 5
    (hit.trans (by decide : 1=(collatzStep^[5]) 5))
  have : oddMoves 5 5=1 := by decide
  omega

theorem Hard.excludes {n H : ℕ} (hard : Hard n H) : ¬ Cheap n H := by
  rintro ⟨p,i,j,hf,hp,hi,_,cost,tie⟩
  have := (hard i hi).2 p (by omega) hf j tie
  omega

/-- Offsets in the block with a direct lower certificate on every meeting. -/
noncomputable def protectedRows (B b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (width b)).filter fun t => Hard (home (B+t)) (horizon b)

/-- Count actual misses in an interval of arbitrary length, at the same horizon. -/
noncomputable def intervalMisses (B N b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun t => ¬ Cheap (home (B+t)) (horizon b)

/-- Offsets within one full block whose one-odd comparison fails. -/
noncomputable def missed (B b : ℕ) := intervalMisses B (width b) b

theorem missed_upper (B b : ℕ) : (missed B b).card ≤ (remaining 236201 (blocks b)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun t => (B+t)%width b)
  · intro t ht
    have h := (Finset.mem_filter.mp (show t ∈ missed B b from ht)).2
    by_contra out
    exact h (outside_cheap out)
  · intro x hx y hy he
    have xlt := Finset.mem_range.mp (Finset.mem_filter.mp (show x ∈ missed B b from hx)).1
    have ylt := Finset.mem_range.mp (Finset.mem_filter.mp (show y ∈ missed B b from hy)).1
    have eq : x ≡ y [MOD width b] := Nat.ModEq.add_left_cancel' B he
    simpa only [Nat.mod_eq_of_lt xlt,Nat.mod_eq_of_lt ylt] using
      (show x%width b=y%width b from eq)

private theorem first_in_block {a D : ℕ} (ha : a<D) (B : ℕ) :
    ∃ j, B ≤ a+D*j ∧ a+D*j < B+D := by
  have div := Nat.mod_add_div B D
  have rem := Nat.mod_lt B (by omega : 0<D)
  by_cases left : B%D ≤ a
  · exact ⟨B/D,by omega,by omega⟩
  · refine ⟨B/D+1,?_,?_⟩ <;> rw [Nat.mul_succ] <;> omega

theorem protected_lower (B b : ℕ) : 2^(38+6*b) ≤ (protectedRows B b).card := by
  classical
  let D := 2^(154+26*b)
  let Q := 2^(38+6*b)
  have prod : D*Q = width b := by
    unfold D Q width blocks
    rw [← pow_add]
    congr 1
    omega
  obtain ⟨a,ha,all⟩ := hard_child b
  obtain ⟨u,lo,hi⟩ := first_in_block ha B
  let r := a+D*u-B
  have eq : B+r=a+D*u := Nat.add_sub_of_le lo
  have small : r<D := by change a+D*u<B+D at hi;omega
  change Q ≤ (protectedRows B b).card
  rw [← Finset.card_range Q]
  apply Finset.card_le_card_of_injOn (fun j => r+D*j)
  · intro j hj
    have jlt : j<Q := Finset.mem_range.mp hj
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      have le := Nat.mul_le_mul_left D jlt
      rw [Nat.mul_succ,prod] at le
      change r+D*j < width b
      omega
    · rw [show B+(r+D*j)=a+D*(u+j) by rw [←Nat.add_assoc,eq];ring]
      exact all (u+j)
  · intro x _ y _ e
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel e)

theorem protected_subset (B b : ℕ) : protectedRows B b ⊆ missed B b := by
  classical
  intro i hi
  obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,h.excludes⟩

/-- The fraction missing the explicit one-odd comparison tends to zero,
yet each block contains a specified positive number of misses. -/
theorem sandwich (B b : ℕ) :
    2^(38+6*b) ≤ (protectedRows B b).card ∧ protectedRows B b ⊆ missed B b ∧
      2^b * (missed B b).card < width b :=
  ⟨protected_lower B b,protected_subset B b,
    (Nat.mul_le_mul_left _ (missed_upper B b)).trans_lt (fraction 236201 b)⟩

/-- On the 352-digit grid the sharper binomial bound applies to the
actual misses in every translated index block. -/
theorem block_352 (B : ℕ) :
    2^68 ≤ (protectedRows B 5).card ∧ protectedRows B 5 ⊆ missed B 5 ∧
      44074*(missed B 5).card < 2^352 := by
  have cap : (remaining 236201 (blocks 5)).card ≤ 3*Nat.choose 352 215 :=
    cap_all 236201 (by decide)
  exact ⟨protected_lower B 5,protected_subset B 5,
    (Nat.mul_le_mul_left 44074 ((missed_upper B 5).trans cap)).trans_lt binomial_check⟩

/-- The 81st point meets the 1/64 test at the representative.
Two doublings put it at four modulo nine, giving a concrete five-step check. -/
theorem example_at_81 :
    (collatzStep^[81]) (home 0) = 3601 ∧ 64*3601 ≤ home 0 ∧
    4*3601%9=4 ∧ 19205%12=5 ∧ 3*19205 < 2*home 0 ∧
    (collatzStep^[5]) 19205=3601 ∧ oddMoves 19205 5=1 := by
  decide +kernel

private theorem misses_add (B N M b : ℕ) :
    (intervalMisses B (N+M) b).card =
      (intervalMisses B N b).card + (intervalMisses (B+N) M b).card := by
  classical
  simp only [intervalMisses,Finset.card_filter,Finset.sum_range_add,Nat.add_assoc]

private theorem tiled (b B q : ℕ) :
    2^b*(intervalMisses B (width b*q) b).card ≤ width b*q := by
  induction q with
  | zero => simp [intervalMisses]
  | succ q ih =>
    rw [Nat.mul_succ,misses_add,Nat.mul_add]
    exact Nat.add_le_add ih (sandwich (B+width b*q) b).2.2.le

/-- Across every sufficiently long interval, one fixed horizon certifies
a price-one comparison for all but a fraction strictly below 1/2^b. -/
theorem uniform_intervals (B N b : ℕ) (large : width (b+1) ≤ N) :
    2^b*(intervalMisses B N (b+1)).card < N := by
  classical
  let W := width (b+1)
  let q := N/W
  have pos : 0<W := Nat.two_pow_pos _
  have le : W*q ≤ N := Nat.mul_div_le N W
  have next : N < W*(q+1) := by
    have e : N%W+W*q=N := Nat.mod_add_div N W
    have h := Nat.mod_lt N pos
    rw [Nat.mul_succ]
    omega
  have incl : intervalMisses B N (b+1) ⊆ intervalMisses B (W*(q+1)) (b+1) := by
    intro x hx
    obtain ⟨bound,hbad⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp bound).trans next),hbad⟩
  have upper : 2^(b+1)*(intervalMisses B (W*(q+1)) (b+1)).card < W*(q+1) := by
    rw [Nat.mul_succ,misses_add,Nat.mul_add]
    exact Nat.add_lt_add_of_le_of_lt (tiled (b+1) B q) (sandwich (B+W*q) (b+1)).2.2
  have less := (Nat.mul_le_mul_left _ (Finset.card_le_card incl)).trans_lt upper
  have length : W*(q+1) ≤ 2*N := by rw [Nat.mul_succ]; change W ≤ N at large; omega
  rw [pow_succ' 2 b,Nat.mul_assoc] at less
  exact Nat.lt_of_mul_lt_mul_left (less.trans_le length)

/-- For any fixed horizon on the original path there are still
arbitrarily large starts defeating every price of at most nine. -/
theorem no_uniform_nine (H B : ℕ) : ∃ k ≥ B, Hard (home k) H := by
  obtain ⟨a,_,hard⟩ := hard_child H
  have lo := Nat.le_mul_of_pos_left B (Nat.two_pow_pos (154+26*H))
  refine ⟨_,lo.trans (Nat.le_add_left _ a),?_⟩
  exact fun t ht => hard B t (ht.trans (by unfold horizon blocks;omega))

end CollatzMarks.Reverse.OneOdd
