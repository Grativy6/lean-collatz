import CollatzMarks.Second.Supply

/-! At the same two prescribed lengths, late entrances can be
constructed and can also be excluded in every component. -/
namespace CollatzMarks.Second
open Entrance PairArrival IntervalMap Reverse Incoming ExitBudget Thin
open private envelope profile_end from CollatzMarks.Window
variable {n r s z a b c B w d : ℕ}

private theorem loop (v t : ℕ) (low : v≤1) : (shortcut^[t]) v≤2 := by
  induction t with
  | zero => simpa using low.trans (by decide : 1≤2)
  | succ t ih =>
    rw [Function.iterate_succ_apply',shortcut]
    split <;> omega

/-- Lower the target to its representative at zero or one. Its
visitor must start at least at two, which rules out any gain. -/
theorem no_sender (shape : Shape r s b c a B w) (tag : n%3^d≤1) :
    ¬Sender n (target n b c w) d := by
  rintro ⟨p,_,small,j,hit,paid⟩
  let L := 2^(b+c+1)
  have even : 2∣L := dvd_pow_self _ (Nat.succ_ne_zero _)
  have high : 2≤L := Nat.le_of_dvd (by unfold L;positivity) even
  have odd : target n b c w%2=1 := by
    have := shape.2.2.2.2.1
    have := dvd_mul_of_dvd_left even (n+1)
    change (L*(n+1)+w)%2=1
    omega
  obtain ⟨t,go,clock⟩ := Cycle.ordinary_to_short odd hit
  have cost := (profile_bill t p).1
  rw [clock] at cost
  let e := odds t p
  let k := n%3^d
  have le : e≤d := cost.ge.trans paid
  have part : 3^e∣n-k :=
    (pow_dvd_pow 3 le).trans ⟨n/3^d,by unfold k;have := Nat.mod_add_div n (3^d);omega⟩
  obtain ⟨q,eq⟩ := part
  have base : n=3^e*q+k := by have : k≤n := Nat.mod_le ..;omega
  have first : 0<w := shape.2.2.2.1
  have value : (shortcut^[t]) p=3^e*(L*q)+(L*(k+1)+w) := by
    rw [go];unfold target
    change L*(n+1)+w=_
    conv_lhs => rw [base]
    ring
  obtain ⟨v,pos,shift,prof⟩ := peel (by omega : 0<L*(k+1)+w) value (rfl : odds t p=e)
  have least : 2≤v := by
    by_contra! tiny
    have limited := loop v t (by omega)
    rw [←profile_end,prof] at limited
    dsimp at limited
    have : L≤L*(k+1) := Nat.le_mul_of_pos_right L (Nat.succ_pos k)
    omega
  have step := (envelope t v).1
  rw [←profile_end,prof] at step
  change 3^e*(v+1)≤2^t*(L*(k+1)+w+1) at step
  have bound : L*(k+1)+w+1≤L*3 := by
    have lo : w<L := shape.below
    have c1 := Nat.mul_le_mul_left L (show k+1≤2 from Nat.succ_le_succ tag)
    omega
  have price : 3^e≤2^t*L := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<(3:ℕ) by decide)
    rw [Nat.mul_assoc]
    exact ((Nat.mul_le_mul_left _ (by omega : 3≤v+1)).trans step).trans
      (Nat.mul_le_mul_left _ bound)
  apply small.not_ge
  rw [base,shift,←Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ price) (tag.trans (by omega))

theorem silent (turn : Turn n r) (long : 2≤r) (tag : n%3^d≤1) :
    ¬Later n r d := by
  rintro ⟨s,one,run,p,lo,small,hit⟩
  rcases (into_rise turn long one run small).mp hit with first|⟨i,live,le,side⟩
  · have last := (final_half small turn long).mp first
    rw [at_last,(left_path turn).1,(left_path turn).2] at last
    exact (blocks small).mp (guarded turn long tag p) last
  obtain ⟨b,c,a,B,w,shape,_,enter⟩ :=
    extract ⟨turn,long,live,(pow_dvd_pow 2 le).trans run⟩ small side
  exact no_sender shape tag ⟨p,lo,small,enter⟩

theorem unresolved (pos : 0<z) (long : 2≤r) (live : 2≤s) (d floor : ℕ) :
    ∃ n>floor, Runs n r s ∧ ¬2^(s+1)∣halfway n r+1 ∧ Meet n z ∧ ¬Later n r d := by
  obtain ⟨n,size,turn,tag,meet,rise,stop⟩ :=
    prescribed pos long (by omega : 1≤s) d 0 floor
  have digits : n%3^d≤1 := by rw [Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp tag)];omega
  exact ⟨n,size,⟨turn,long,live,rise⟩,stop,meet,silent turn long digits⟩

end CollatzMarks.Second
