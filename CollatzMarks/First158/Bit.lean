import CollatzMarks.First158.Answer

/-! The last bit selects the first meeting against all smaller
checkpoints. Both alternatives have the same parities through
the 79th halving. -/
namespace CollatzMarks.First158
open ClockGap Reverse
variable {i j n p t x : ℕ}

def index : ℕ :=
  340861967629252172858031802508078165085237597743218732974761629502196757

theorem reference : segmentAt 158 80 index := by
  rw [binary];unfold index Side.turn;decide +kernel

theorem short_class (t : ℕ) : segmentAt 158 79 t ↔ t%2^237=index%2^237 :=
  cylinder (previous reference)

theorem full_class (t : ℕ) : segmentAt 158 80 t ↔ t%2^238=index := by
  rw [cylinder reference]
  change t%2^238=index%2^238 ↔ _
  rw [Nat.mod_eq_of_lt (by unfold index;decide +kernel : index<2^238)]

private theorem even_stop (seg : segmentAt 158 79 t) :
    segmentAt 158 80 t ↔ 2∣(collatzStep^[415]) (Side.home t) := by
  rw [segmentAt,and_iff_right seg.1,(fall_at seg).1,show 80=79+1 by decide,pow_succ 2 79]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) ,Nat.mul_dvd_mul_left _⟩

private theorem enough (seg : segmentAt 158 79 t) :
    Side.home t≤(collatzStep^[415]) (Side.home t) := by
  have bal := Side.height seg.1
  have dst : Side.high 158 t=2^79*((collatzStep^[415]) (Side.home t)) := (fall_at seg).1
  rw [dst,Nat.mul_succ (2^158),←Nat.mul_assoc,←pow_add] at bal
  have big : Side.home t≤Side.turn t := by clear * - t;unfold Side.home Side.turn;omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (158+79))
  apply Nat.le_of_add_le_add_right (b:=2^158)
  rw [bal]
  apply le_trans _ (Nat.mul_le_mul_right (Side.turn t+1)
    (by decide +kernel : 2^(158+79)≤3^158))
  rw [Nat.mul_succ (2^(158+79))]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ big) (by decide +kernel)

private theorem preceding (high : p<x) (odd : ¬2∣x)
    (go : (collatzStep^[j]) p=x) : ∃ b, (collatzStep^[b]) p=2*x ∧ oddMoves p b=oddMoves p j := by
  cases j with
  | zero => rw [Function.iterate_zero_apply] at go;omega
  | succ j =>
    rw [Function.iterate_succ_apply',collatzStep] at go
    split at go
    · next par =>
      rw [Nat.even_iff] at par
      exact ⟨j,by omega,by rw [oddMoves,oddUpdate,if_pos par,Nat.add_zero]⟩
    next par =>
      rw [Nat.even_iff] at par;omega

theorem last (seg : segmentAt 158 79 t) :
    Side.By t 6 415 ↔ segmentAt 158 80 t := by
  refine ⟨?_,fun h => (early h).mpr le_rfl⟩
  intro yes
  rw [even_stop seg]
  by_contra odd
  obtain ⟨p,lt,mark,hit⟩ := yes
  rw [Entrance.at_last] at hit
  obtain ⟨j,go,pay⟩ := hit
  obtain ⟨b,h,cost⟩ := preceding (lt.trans_le (enough seg)) odd go
  have pre : segmentAt 158 78 t :=
    ⟨seg.1,(pow_dvd_pow 2 (by decide : 78≤79)).trans seg.2⟩
  have a : oddMoves (Side.home t) 414=166 := (fall_at pre).2
  have z : oddMoves (Side.home t) 415=166 := (fall_at seg).2
  have prev : (collatzStep^[414]) (Side.home t)=2*((collatzStep^[415]) (Side.home t)) := by
    have eq := (fall_at pre).1.symm.trans (fall_at seg).1
    rw [show 79=78+1 by decide,pow_succ 2 78,Nat.mul_assoc] at eq
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) eq
  apply lower pre
  exact ⟨p,lt,mark,414,le_rfl,b,h.trans prev.symm,by rw [cost,a,←z];exact pay⟩

theorem decide_bit (u : ℕ) :
    Side.By (index+2^237*u) 6 415 ↔ u%2=0 := by
  have h : segmentAt 158 79 (index+2^237*u) :=
    (short_class _).mpr (Nat.add_mul_mod_self_left ..)
  rw [last h,full_class]
  have eq : index%2^238=index := Nat.mod_eq_of_lt (by unfold index;decide +kernel)
  conv_lhs => rhs;rw [←eq]
  change index+2^237*u ≡ index [MOD 2^238] ↔ _
  rw [Nat.add_modEq_left_iff,show 238=237+1 by decide,pow_succ 2 237]
  exact ⟨fun m => Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) m),
    fun m => Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero m)⟩

end CollatzMarks.First158
