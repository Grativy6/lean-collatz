import CollatzMarks.Sender

/-! Controls where the new witness changes the result, and a family
showing why the sixty-fifth shortcut needs its own comparison. -/
namespace CollatzMarks.NewTests
open Origin Trade TernaryPrice
open private twos_pow from CollatzMarks.Trade

theorem old_sample :
    Exit.Pass 10 27797316 ∧ extra (Exit.start 27797316)=false ∧
    Rewind.unresolved 27797316 (Exit.excess 27797316) ∧
    ¬LateSwap.Scheduled 27797316 ∧ ¬Front.retained 10 27797316 := by
  refine ⟨by decide +kernel,?_,?_,?_,?_⟩
  · rw [extra,at4,at6,at7]; decide +kernel
  · unfold Rewind.unresolved;decide +kernel
  · rw [LateSwap.scheduled_iff];decide +kernel
  · rintro ⟨_,_,test,_⟩
    have dip := test.1 (by decide +kernel) ⟨5,by decide⟩
    exact (by decide +kernel : ¬ 7817995 ≤ (shortcut^[5]) 7817995) dip

theorem smaller :
    (collatzStep^[35]) 20361727=46438940 ∧
    (collatzStep^[13]) 8153887=46438940 ∧
    8153887<20361727 ∧ 8153887%3≠0 ∧
    20361727<30959293 ∧ (collatzStep^[2]) 30959293=46438940 := by
  decide +kernel

def q (t : ℕ) := 21743700+2^10*3^15*t
def n (t : ℕ) := 20361727+2^21*3^8*t
def a (t : ℕ) := 1358981+2^6*3^15*t

theorem source (t : ℕ) : Source (q t) (n t) 7 := by
  refine ⟨Or.inl ?_,39769+2^12*3^8*t,?_,?_⟩
  · unfold n;norm_num;omega
  · unfold q;ring
  · unfold n;ring

theorem affordable (t : ℕ) : RunPair.Settled (n t) := by
  have e : q t=16*a t+4 := by unfold q a;ring
  exact Rewind.first_family (e ▸ source t) (by decide)

theorem earlier (t : ℕ) :
    Exit.Pass 6 (q t) ∧ extra (n t)=false ∧ ¬LateSwap.Scheduled (q t) ∧
    ¬Front.retained 6 (q t) := by
  have src := source t
  have dec := unique src
  have start : Exit.start (q t)=n t := by simp [Exit.start,dec]
  have run : Exit.excess (q t)=7 := by simp [Exit.excess,dec]
  have e : q t=16*a t+4 := by unfold q a;ring
  have one : q t%16=4 ∧ q t/16=a t := by omega
  have mod : q t%10368=2004 := by unfold q;norm_num;omega
  have v : n t%6561=2944 := by unfold n;norm_num;omega
  have q32 : q t%32=20 := by unfold q;norm_num;omega
  have raw : 27*a t+8+1=2^4*(2293281+4*3^18*t) := by unfold a;ring
  have odd : Odd (2293281+4*3^18*t) := Nat.odd_iff.mpr (by omega)
  have same : n t ≡ n 0 [MOD 2^6] := by unfold n Nat.ModEq;norm_num;omega
  refine ⟨?_,?_,?_,?_⟩
  · unfold Exit.Pass
    rw [start,run,Guards.read_equal 8 same,PairGate.active_period,mod]
    refine ⟨by decide,by unfold n;omega,⟨?_,fun h => False.elim (by omega)⟩,?_,by decide +kernel⟩
    · intro _
      refine ⟨le_rfl,?_⟩
      unfold Trade.long
      rw [one.2,raw,twos_pow odd]
      dsimp only [cost]
      omega
    · rw [←Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 6561),v];decide
  · rw [←extra_mod,v,extra,at4,at6,at7];decide
  · rw [LateSwap.scheduled_iff]
    have pow : 55*q t+36=2^4*(74743971+3520*3^15*t) := by unfold q;ring
    rw [pow,twos_pow (Nat.odd_iff.mpr (show (74743971+3520*3^15*t)%2=1 by omega))]
    exact (by decide : ¬(4%6=5))
  · rintro ⟨_,bad,_⟩
    have := bad.1 one.1
    omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- The affine controls attaining the 64-step bound also survive
the older tests through depth 84 and the direct search through price 8. -/
theorem edge_front (t : ℕ) :
    Front.retained 84 (Near.Edge.q t) ∧ ¬Front.retained 85 (Near.Edge.q t) := by
  let Q := Near.Edge.q t
  let N := Near.Edge.n t
  have dec : decode Q=some (N,10) := unique (Near.Edge.source t)
  have start : Exit.start Q=N := by simp [Exit.start,dec]
  have run : Exit.excess Q=10 := by simp [Exit.excess,dec]
  have e : Q=64*Near.Edge.z t+4 := rfl
  have a : Q%64=4 ∧ Q/64=Near.Edge.z t := by omega
  have big : 4478976<N := (Near.Edge.price t).1
  have mod : Q%10368=708 := by unfold Q Near.Edge.q Near.Edge.z;norm_num;omega
  have v : N%6561=1216 := by unfold N Near.Edge.n;norm_num;omega
  have same : N ≡ Near.Edge.n 0 [MOD 2^85] := by
    unfold N Near.Edge.n Nat.ModEq
    norm_num;omega
  have prior := Guards.read_equal 8 (same.of_dvd (pow_dvd_pow 2 (by decide : 84≤85)))
  have warm : Guards.read 8 N 84≠Guards.Mode.out := by rw [prior];decide +kernel
  have cold : Guards.read 8 N 85=Guards.Mode.out := by rw [Guards.read_equal 8 same];decide +kernel
  have hold : Trade.hold Q 10 := by
    refine ⟨fun _ => ⟨by decide,?_⟩,fun h => False.elim (by omega)⟩
    unfold Trade.long
    let z := 27*(Q/16)+8+1
    have e0 : z%4=1 := by unfold z;omega
    have odd := Nat.odd_iff.mpr (by omega : z%2=1)
    have eq : twos z=(0,z) := by simpa only [pow_zero,one_mul] using twos_pow odd 0
    change (3^(twos z).1*(twos z).2)%4=1 ∧ 12<cost 10 (twos z).1 3
    rw [eq]
    exact ⟨by simpa using e0,(by decide : 12 < cost 10 0 3)⟩
  change Front.retained 84 Q ∧ ¬Front.retained 85 Q
  refine ⟨⟨⟨?_,?_⟩,?_,?_,?_⟩,?_⟩
  · unfold Exit.Pass
    rw [start,run,PairGate.active_period,mod]
    exact ⟨by decide,big,hold,by rw [←Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 6561),v];decide,warm⟩
  · rw [start,←extra_mod,v,extra,at4,at6,at7];decide
  · rw [run];unfold Rewind.unresolved;omega
  · rw [run]
    refine ⟨fun _ i => ?_,fun h => False.elim (by omega)⟩
    rw [a.2,show 18*Near.Edge.z t+1=Near.Edge.p t by unfold Near.Edge.p Near.Edge.w;omega]
    exact Near.Edge.early t i.val (by omega)
  · rw [LateSwap.scheduled_iff]
    obtain ⟨u,hu⟩ : ∃ u, 55*Q+36=2^6*u ∧ u%2=1 := by
      have rem : Q%128=68 := by unfold Q Near.Edge.q Near.Edge.z;norm_num;omega
      exact ⟨(55*Q+36)/64, by omega⟩
    rw [hu.1,twos_pow (Nat.odd_iff.mpr hu.2)]
    exact (by decide : ¬(6%6=5))
  · intro hit
    have prior := hit.1.1.2.2.2.2
    rw [start,cold] at prior
    exact prior rfl

end CollatzMarks.NewTests
