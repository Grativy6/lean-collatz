import CollatzMarks.ExitRay

/-! Fixed binary and ternary prefixes need not carry the outcome of
a later pair test, even with the lengths of both odd runs known.
Both original starting values in the construction reach one. -/

namespace CollatzMarks.Lost
open Origin Trade Roll
open private reachable from CollatzMarks.Thin
open private all_odd from CollatzMarks.Guards.Mass
open private twos_pow from CollatzMarks.Trade
open private phase_two phase_three from CollatzMarks.ExitRay

/-- r counts the initial odd inputs beyond the first two. s counts
the extra odds after entry at step six on the left of the pair. -/
structure Row (d r s b q : ℕ) : Prop where
  origin : decode q=some (Exit.start q,r)
  above : 4478976<Exit.start q
  gone : ReachesOne (Exit.start q)
  static : PairGate.active q
  guard : Guards.read 8 (Exit.start q) d≠Guards.Mode.out
  ternary : Exit.start q % 27 = 1
  source_digits : ∃ u, 4*q+3=3^r*u ∧ u ≡ 817 [MOD 3^(b+3)] ∧
    Exit.start q+1=2^(r+2)*u
  offset : q%16=4 ∧ ∃ v, 27*(q/16)+9=2^s*v ∧ Odd v

/-- Collect an arbitrarily large member of the two congruence
classes whose left side is known to converge. -/
private theorem choose (s t j l B : ℕ) :
    ∃ a≥B, a ≡ j [MOD 2^(s+2)] ∧ a ≡ l [MOD 3^t] ∧ ReachesOne (288*a+85) := by
  have co : Nat.Coprime (2^(s+2)) (3^t) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  let z := Nat.chineseRemainder co j l
  obtain ⟨k,large,done⟩ := Progression.convergent_in_every_address (s+7) (t+2) (288*z.val+85) B
  let a := z.val+2^(s+2)*3^t*k
  have eq : a ≡ z.val [MOD 2^(s+2)*3^t] := Nat.add_mul_mod_self_left _ _ _
  have high := Nat.le_mul_of_pos_left k (show 0<2^(s+2)*3^t by positivity)
  refine ⟨a,by unfold a;omega,(eq.of_dvd (dvd_mul_right _ _)).trans z.property.1,
    (eq.of_dvd (dvd_mul_left _ _)).trans z.property.2,?_⟩
  rw [show 288*a+85 = 288*z.val+85+2^(s+7)*3^(t+2)*k by
    unfold a;ring]
  exact done

private theorem cancel {p j t x y : ℕ} (pos : 0<p) (h : x ≡ p^j*y [MOD p^(j+t)]) :
    ∃ u, x=p^j*u ∧ u ≡ y [MOD p^t] := by
  rw [pow_add] at h
  have dv : p^j ∣ x := Nat.modEq_zero_iff_dvd.mp
    ((h.of_dvd (dvd_mul_right _ _)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨u,rfl⟩ := dv
  exact ⟨u,rfl,Nat.ModEq.mul_left_cancel' (by positivity) h⟩

private theorem prepare (d a b B t : ℕ) (kind : t=9 ∨ t=63) :
    let r := Exit.run (d+a)
    let s := 18*(a+1)
    ∃ j≥B, ∃ u v, 64*j+19=3^r*u ∧ u ≡ 817 [MOD 3^(b+3)] ∧
      27*j+9=2^s*v ∧ v%4=t%4 ∧ ReachesOne (288*j+85) := by
  intro r s
  have er : 3^r%64=3 := phase_three ((d+a)/144+1)
  have es : 2^s%27=1 := by
    have e := (show 2^18 ≡ 1 [MOD 27] by decide).pow (a+1)
    rw [←pow_mul,one_pow] at e
    exact e
  have binary : ∃ j, 27*j+9=2^s*t := by
    have rem : 2^s*t ≡ 1*9 [MOD 27] :=
      Nat.ModEq.mul (show 2^s ≡ 1 [MOD 27] from es) (show t ≡ 9 [MOD 27] by
        rcases kind with rfl|rfl <;> decide)
    change (2^s*t)%27=9 at rem
    exact ⟨(2^s*t)/27,by omega⟩
  have ternary : ∃ l, 64*l+19=3^r*817 := by
    have rem : 3^r*817 ≡ 3*817 [MOD 64] :=
      Nat.ModEq.mul_right 817 (show 3^r ≡ 3 [MOD 64] from er)
    change (3^r*817)%64=19 at rem
    exact ⟨(3^r*817)/64,by omega⟩
  obtain ⟨j,hj⟩ := binary
  obtain ⟨l,hl⟩ := ternary
  obtain ⟨m,large,eq2,eq3,done⟩ := choose s (r+(b+3)) j l B
  have e2 := (eq2.mul_left 27).add_right 9
  have e3 := (eq3.mul_left 64).add_right 19
  rw [hj] at e2
  rw [hl] at e3
  obtain ⟨v,hv,mv⟩ := cancel (by decide : 0<2) e2
  obtain ⟨u,hu,mu⟩ := cancel (by decide : 0<3) e3
  exact ⟨m,large,u,v,hu,mu,hv,mv,done⟩

set_option maxHeartbeats 500000 in
theorem construct (d a b B t : ℕ) (kind : t=9 ∨ t=63) :
    let r := Exit.run (d+a)
    let s := 18*(a+1)
    ∃ q≥B, Row d r s b q ∧ (Exit.Pass d q ↔ t=9) ∧
      (t=63 → First q (6+2*s+2)) ∧ (t=9 → ∃ w, Swap q (6+2*s+2) w) := by
  intro r s
  obtain ⟨j,large,u,v,fac,mu,off,mv,done⟩ := prepare d a b B t kind
  change 64*j+19=3^r*u at fac
  change 27*j+9=2^s*v at off
  let q := 16*j+4
  let n := 2^(r+2)*u-1
  have rhi : 144≤r ∧ d≤r := by clear * - r;unfold r Exit.run;omega
  have hi : 7≤u := by
    have e : u ≡ 817 [MOD 27] := mu.of_dvd (pow_dvd_pow 3 (by omega : 3≤b+3))
    change u%27=7 at e
    omega
  have start : n+1=2^(r+2)*u := by
    unfold n
    exact Nat.sub_add_cancel (by have := Nat.mul_pos (Nat.two_pow_pos (r+2)) (by omega : 0<u);omega)
  have big : 4478976<n := by
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 20≤r+2)) hi
    norm_num at this
    clear * - this start
    omega
  have n27 : n%27=1 := by
    have e : u ≡ 817 [MOD 27] := mu.of_dvd (pow_dvd_pow 3 (by omega : 3≤b+3))
    have x := Nat.ModEq.mul (show 2^(r+2) ≡ 8 [MOD 27] from phase_two ((d+a)/144+1)) e
    rw [←start] at x
    change (n+1)%27=2 at x
    clear * - x
    omega
  have n4 : n%4=3 := by
    clear * - start
    rw [pow_add,Nat.mul_comm (2^r),Nat.mul_assoc] at start
    omega
  have e : 4*q+3=3^r*u := by clear * - q fac;unfold q;omega
  have src : Source q n r := ⟨by clear * - n4 n27;unfold phase;omega,u,e,start⟩
  have dec := unique src
  have orig : Exit.start q=n := by simp [Exit.start,dec]
  have ex : Exit.excess q=r := by simp [Exit.excess,dec]
  obtain ⟨_,rise,_,hit,_⟩ := Origin.replay dec
  have good : ReachesOne n := by
    obtain ⟨i,hi'⟩ := reachable n (r+3)
    rw [←reachesOne_iterate_iff n i,hi',hit,show 18*q+13=288*j+85 by clear * - q;unfold q;omega]
    exact done
  have read := all_odd (show RunPair.Rising n d from fun i l => rise i (by exact l.trans_le (rhi.2.trans (Nat.le_add_right _ _))))
  have q81 : q%81=60 := by
    have dv : 81 ∣ 4*q+3 := by
      rw [e]
      exact (show 3^4 ∣ 3^r from pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)
    clear * - dv
    omega
  have even : 2 ∣ 27*j+9 := by
    rw [off]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (show s≠0 by unfold s;omega)) _
  have act : PairGate.active q := by
    unfold PairGate.active PairGate.keep
    rw [if_pos q81]
    clear * - even q81
    unfold q at q81 ⊢
    exact ⟨Or.inl (by omega),by omega,by omega⟩
  have odd : Odd v := Nat.odd_iff.mpr (by clear * - mv kind;omega)
  have sign : (3^s*v)%4=t%4 := by
    have k := (show 3^18 ≡ 1 [MOD 4] by decide).pow (a+1)
    rw [←pow_mul,one_pow] at k
    exact (k.mul_right v).trans (show 1*v ≡ t [MOD 4] by rw [one_mul];exact mv)
  have rem : q%16=4 ∧ q/16=j ∧ q%32≠19 := by clear * - q;unfold q;omega
  have tag : Row d r s b q := by
    refine ⟨?_,?_,?_,act,?_,?_,?_,rem.1,v,?_,odd⟩
    · rwa [orig]
    · rwa [orig]
    · rwa [orig]
    · rwa [orig]
    · rwa [orig]
    · rw [orig]
      exact ⟨u,e,mu,start⟩
    · rw [rem.2.1];exact off
  obtain ⟨z,hoff,hout⟩ := (first_entry j).rising (show 27*j+8+1=2^s*v from off)
  refine ⟨q,by clear * - q large;unfold q;omega,tag,?_,?_,?_⟩
  · have iff_long : Trade.long r 3 (27*j+8) ↔ t=9 := by
      unfold Trade.long
      rw [show 27*j+8+1=2^s*v from off,twos_pow odd]
      dsimp only [cost]
      clear * - sign rhi kind
      omega
    unfold Exit.Pass
    rw [ex]
    constructor
    · intro pass
      have test := pass.2.2.1.1 rem.1
      rw [rem.2.1] at test
      exact iff_long.mp test.2
    · intro eq
      refine ⟨act,tag.above,⟨?_,fun h => (rem.2.2 h).elim⟩,?_,tag.guard⟩
      · rw [rem.2.1]
        exact fun _ => ⟨by clear * - rhi;omega,iff_long.mpr eq⟩
      · rw [tag.ternary];exact (by decide : 1 ∈ Guards.ternary)
  · intro eq
    exact hoff.hit (by clear * - eq hout sign;omega)
  · intro eq
    obtain ⟨w,_,sw⟩ := hoff.restart (by clear * - eq hout sign;omega)
    exact ⟨w,sw⟩

private theorem congruent {a b d r s q p : ℕ} (low : a≤r) (high : a≤s)
    (x : Row d r s b q) (y : Row d r s b p) :
    q ≡ p [MOD 2^a*3^b] ∧ Exit.start q ≡ Exit.start p [MOD 2^a*3^b] := by
  obtain ⟨u,eu,mu,nu⟩ := x.source_digits
  obtain ⟨v,ev,mv,nv⟩ := y.source_digits
  have cop : Nat.Coprime (2^a) (3^b) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have common : u ≡ v [MOD 3^b] :=
    (mu.trans mv.symm).of_dvd (pow_dvd_pow _ (by omega : b≤b+3))
  have binary : q/16 ≡ p/16 [MOD 2^a] := by
    have dz (j : ℕ) (h : Row d r s b j) : 27*(j/16)+9 ≡ 0 [MOD 2^a] := by
      obtain ⟨w,hw,_⟩ := h.offset.2
      rw [hw]
      exact Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow _ high).trans (dvd_mul_right _ _))
    have e := Nat.ModEq.add_right_cancel' _ ((dz q x).trans (dz p y).symm)
    exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 27).pow_left _) e
  constructor <;> apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp <;> constructor
  · have e := (binary.mul_left 16).add_right 4
    rw [show 16*(q/16)+4=q by have := x.offset.1;omega,
        show 16*(p/16)+4=p by have := y.offset.1;omega] at e
    exact e
  · have eq := common.mul_left (3^r)
    rw [←eu,←ev] at eq
    exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 4).pow_left _)
      (Nat.ModEq.add_right_cancel' _ eq)
  · apply Nat.ModEq.add_right_cancel' 1
    rw [nu,nv]
    have div : 2^a ∣ 2^(r+2) := pow_dvd_pow _ (by omega)
    exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left div u))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left div v)).symm
  · apply Nat.ModEq.add_right_cancel' 1
    rw [nu,nv]
    exact common.mul_left _

/-- A genuine collision for the finite test, without assuming any
failure of Collatz. The pass and the direct meeting both converge. -/
theorem indistinguishable (d a b B : ℕ) :
    ∃ q≥B, ∃ p≥B, ∃ r s, Row d r s b q ∧ Row d r s b p ∧
      q ≡ p [MOD 2^a*3^b] ∧ Exit.start q ≡ Exit.start p [MOD 2^a*3^b] ∧
      Exit.Pass d q ∧ ¬Exit.Pass d p ∧
      (∃ w, Swap q (6+2*s+2) w) ∧ First p (6+2*s+2) := by
  obtain ⟨q,lo,row,hold,_,trade⟩ := construct d a b B 9 (.inl rfl)
  obtain ⟨p,hi,other,drop,hit,_⟩ := construct d a b B 63 (.inr rfl)
  obtain ⟨same,origin⟩ := congruent (a:=a) (by unfold Exit.run;omega) (by omega) row other
  exact ⟨q,lo,p,hi,_,_,row,other,same,origin,hold.mpr rfl,fun ok => by
    have := drop.mp ok;omega,trade rfl,hit rfl⟩

theorem no_fixed_digits (d a b B : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Prop)
    (correct : ∀ q≥B, ∀ r s, Row d r s b q →
      (f (q%(2^a*3^b)) (Exit.start q%(2^a*3^b)) r s ↔ Exit.Pass d q)) :
    False := by
  obtain ⟨q,hq,p,hp,r,s,rq,rp,eq,en,yes,no,_⟩ := indistinguishable d a b B
  have e := (correct q hq r s rq).mpr yes
  rw [show q%(2^a*3^b)=p%(2^a*3^b) from eq,
      show Exit.start q%(2^a*3^b)=Exit.start p%(2^a*3^b) from en] at e
  exact no ((correct p hp r s rp).mp e)

private theorem description {d r s b q v : ℕ} (row : Row d r s b q)
    (e : 27*(q/16)+9=2^s*v) (odd : Odd v) :
    Exit.Pass d q ↔ 7≤r ∧ (3^s*v)%4=1 ∧ 12 < cost r s 3 := by
  have run : Exit.excess q=r := by simp [Exit.excess,row.origin]
  have rem16 : q%16=4 := row.offset.1
  have tag : Trade.long r 3 (27*(q/16)+8) ↔ (3^s*v)%4=1 ∧ 12<cost r s 3 := by
    unfold Trade.long
    rw [show 27*(q/16)+8+1=2^s*v from e,twos_pow odd]
  unfold Exit.Pass
  rw [run]
  constructor
  · intro yes
    obtain ⟨a,c⟩ := yes.2.2.1.1 rem16
    exact ⟨a,tag.mp c⟩
  · rintro ⟨a,c⟩
    refine ⟨row.static,row.above,⟨fun _ => ⟨a,tag.mpr c⟩,fun h => False.elim (by omega)⟩,?_,row.guard⟩
    rw [row.ternary]
    exact (by decide : 1 ∈ Guards.ternary)

/-- Knowing the offset run already fixes every lower bit of q. -/
theorem lower_bits {d r s b q p : ℕ} (x : Row d r s b q) (y : Row d r s b p) :
    q ≡ p [MOD 2^(s+5)] := by
  obtain ⟨rq,u,eu,ou⟩ := x.offset
  obtain ⟨rp,v,ev,ov⟩ := y.offset
  have parity : u ≡ v [MOD 2] := (Nat.odd_iff.mp ou).trans (Nat.odd_iff.mp ov).symm
  have e := parity.mul_left' (2^s)
  rw [←eu,←ev,←pow_succ] at e
  have small : q/16 ≡ p/16 [MOD 2^(s+1)] := Nat.ModEq.cancel_left_of_coprime
    ((by decide : Nat.Coprime 2 27).pow_left _) (Nat.ModEq.add_right_cancel' _ e)
  have reply := (small.mul_left' 16).add_right 4
  rw [show 16*(q/16)+4=q by omega,show 16*(p/16)+4=p by omega] at reply
  rw [show s+5=4+(s+1) by omega,pow_add]
  exact reply

/-- The next bit suffices. All other inputs to the decision are
either fixed by Row, or supplied as the two run lengths. -/
theorem next_bit {d r s b q p : ℕ} (x : Row d r s b q) (y : Row d r s b p)
    (same : q ≡ p [MOD 2^(s+6)]) : Exit.Pass d q ↔ Exit.Pass d p := by
  obtain ⟨rq,u,eu,ou⟩ := x.offset
  obtain ⟨rp,v,ev,ov⟩ := y.offset
  have m : 16*(q/16) ≡ 16*(p/16) [MOD 16*2^(s+2)] := by
    apply Nat.ModEq.add_right_cancel' 4
    rw [show 16*(q/16)+4=q by omega,show 16*(p/16)+4=p by omega]
    rw [show s+6=4+(s+2) by omega,pow_add] at same
    exact same
  have e := ((Nat.ModEq.mul_left_cancel' (by decide : 16≠0) m).mul_left 27).add_right 9
  rw [eu,ev,pow_add 2 s 2] at e
  have uv : u ≡ v [MOD 4] := Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos _).ne' e
  have result : (3^s*u)%4=(3^s*v)%4 := uv.mul_left _
  rw [description x eu ou,description y ev ov,result]

/-- Arbitrarily far out, the next bit is also necessary for this test.
It still reveals no difference in actual convergence. -/
theorem sharp (d a b B : ℕ) :
    ∃ q≥B, ∃ p≥B, ∃ r s, a≤s ∧ Row d r s b q ∧ Row d r s b p ∧
      q ≡ p [MOD 2^(s+5)] ∧ ¬ q ≡ p [MOD 2^(s+6)] ∧
      q ≡ p [MOD 2^a*3^b] ∧ Exit.start q ≡ Exit.start p [MOD 2^a*3^b] ∧
      Exit.Pass d q ∧ ¬Exit.Pass d p := by
  obtain ⟨q,lo,row,hold,_,_⟩ := construct d a b B 9 (.inl rfl)
  obtain ⟨p,hi,other,drop,_,_⟩ := construct d a b B 63 (.inr rfl)
  obtain ⟨same,origin⟩ := congruent (a:=a) (by unfold Exit.run;omega) (by omega) row other
  have yes := hold.mpr rfl
  have no : ¬Exit.Pass d p := fun ok => by have := drop.mp ok;omega
  exact ⟨q,lo,p,hi,_,_,by omega,row,other,lower_bits row other,
    fun eq => no ((next_bit row other eq).mp yes),same,origin,yes,no⟩


set_option maxRecDepth 8192 in
/-- A small checked pair. Nine low bits and even the old modulus
agree. The tenth bit changes the test. Both starts reach one. -/
theorem tenth :
    decode 21743700=some (20361727,7) ∧ decode 112442964=some (105296383,7) ∧
    21743700%41472=12372 ∧ 112442964%41472=12372 ∧
    20361727%41472=40447 ∧ 105296383%41472=40447 ∧
    21743700%1024=84 ∧ 112442964%1024=596 ∧
    (twos (27*(21743700/16)+9)).1=4 ∧ (twos (27*(112442964/16)+9)).1=4 ∧
    Exit.Pass 6 21743700 ∧ ¬Exit.Pass 6 112442964 ∧
    Swap 21743700 16 15479646 ∧
    (collatzStep^[16]) (left 112442964)=1440895108 ∧
    (collatzStep^[16]) (right 112442964)=1440895108 ∧
    (collatzStep^[221]) 20361727=1 ∧ (collatzStep^[394]) 105296383=1 := by
  unfold Swap atLeft atRight
  decide +kernel

end CollatzMarks.Lost
