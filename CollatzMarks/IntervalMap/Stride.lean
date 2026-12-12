import CollatzMarks.IntervalMap.Price

/-! The 18-step optimum has an exact stride. An identity on all
multiples of the stride is stronger than a hit at just one argument. -/
namespace CollatzMarks.IntervalMap.Trial
open PairMap Reverse
open private shift from CollatzMarks.Mirror.At53.Entries

private def admissible (y : ℕ) : Prop :=
  ∃ x ∈ row 27, ∃ i ∈ Finset.range 17, (collatzStep^[i]) x=(collatzStep^[i+2]) y ∧
    oddMoves x i+1=oddMoves y (i+2) ∧ i-oddMoves x i≤11

private instance (y : ℕ) : Decidable (admissible y) := by unfold admissible;infer_instance

set_option maxHeartbeats 1000000 in
private theorem table : ∀ y ∈ span 10 21, admissible y := by decide +kernel

/-- The same short route works in each of the five possible landing rows. -/
theorem uniform {s : ℕ} (lo : 10≤s) (hi : s≤14) (t : ℕ) :
    Sample (row 27) (row s) 3 2 18 (4096*t) := by
  intro y hy
  rw [member] at hy
  obtain ⟨x,hx,i,li,eq,moves,le⟩ := table y (member.mpr (by omega))
  rw [Finset.mem_range] at li
  refine ⟨x,hx,i,by omega,i+2,by omega,?_⟩
  let a := oddMoves x i
  let v := 2^(11-(i-a))*t
  have low : a ≤ i := Mirror.moves_le x i
  have pad : 2^(i-a)*2^(11-(i-a))=2048 := by
    unfold a;rw [←pow_add,show i-oddMoves x i+(11-(i-oddMoves x i))=11 by omega];rfl
  have l : 3*(4096*t)=2^(i-a)*(2*(3*v)) := by
    unfold v
    rw [show 4096=2*(2^(i-a)*2^(11-(i-a))) by rw [pad]]
    ring
  have r : 2*(4096*t)=2^(i+2-(a+1))*(2*v) := by
    unfold v
    rw [show i+2-(a+1)=i-a+1 by omega,pow_succ,
        show 4096=2*(2^(i-a)*2^(11-(i-a))) by rw [pad]]
    ring
  rw [l,r,(shift (x:=x) (k:=a) (t:=i) eq rfl (3*v)).1,
    (shift (x:=y) (k:=a+1) (t:=i+2) rfl moves.symm v).1,pow_succ];ring

private theorem invert {u : ℕ} (odd : u%2=1) (k : ℕ) : ∃ t c, u*t=1+2^k*c := by
  induction k with
  | zero => exact ⟨1,u-1,by simp;omega⟩
  | succ k ih =>
    obtain ⟨t,c,eq⟩ := ih
    by_cases even : c%2=0
    · exact ⟨t,c/2,by rw [eq,pow_succ,Nat.mul_assoc,show 2*(c/2)=c by omega]⟩
    refine ⟨t+2^k,(c+u)/2,?_⟩
    rw [Nat.mul_add,eq,pow_succ,Nat.mul_assoc,show 2*((c+u)/2)=c+u by omega];ring

private theorem middle {m : ℕ} (pos : 0<m) (miss : ¬4096∣m) (B : ℕ) :
    ∃ t k, B<k ∧ m*t=2048+2^19*k := by
  obtain ⟨e,u,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  have le : e≤11 := by
    by_contra! no
    exact miss ((pow_dvd_pow 2 (by omega : 12≤e)).trans (dvd_mul_right ..))
  obtain ⟨b,c,eq⟩ := invert (Nat.odd_iff.mp odd) 8
  refine ⟨2^(11-e)*b+2^19*(B+1),c+2^e*u*(B+1),?_,?_⟩
  · have := Nat.le_mul_of_pos_left (B+1) pos
    omega
  have step : 2^e*2^(11-e)=2048 := by rw [←pow_add,show e+(11-e)=11 by omega];rfl
  calc
    _ = 2^e*2^(11-e)*(u*b)+2^19*(2^e*u*(B+1)) := by ring
    _ = _ := by rw [step,eq];ring

theorem stride {s m : ℕ} (lo : 10≤s) (hi : s≤14) (pos : 0<m) :
    (∀ t, Sample (row 27) (row s) 3 2 18 (m*t)) ↔ 4096∣m := by
  constructor
  · intro all
    by_contra miss
    obtain ⟨t,k,big,eq⟩ := middle pos miss (4^18*11000)
    obtain ⟨x,hx,i,li,j,lj,hit⟩ := all t 14 (member.mpr (by omega))
    have bound := member.mp hx
    rw [eq, Nat.mul_add 3, Nat.mul_add 2, ←Nat.add_assoc, ←Nat.add_assoc] at hit
    have far : 4^18*(x+3*2048+(14+2*2048))<k :=
      (Nat.mul_le_mul_left _ (by omega : x+3*2048+(14+2*2048)≤11000)).trans_lt big
    have edge : Edge 3 2 18 (x+3*2048) (14+2*2048) :=
      ⟨i,li,j,lj,recover li lj far hit⟩
    have test := (at_limit (by decide : 0<3) (by decide : 16≤18) le_rfl (.inr rfl)
      (by rfl : RateEq 3 2 18 16 18 0 1)).mp edge
    have reject : ¬∃ x ∈ row 27,
        (collatzStep^[16]) (x+3*2048)=(collatzStep^[18]) (14+2*2048) ∧
        oddMoves (x+3*2048) 16+1=oddMoves (14+2*2048) 18+0 := by decide +kernel
    exact reject ⟨x,hx,test⟩
  rintro ⟨k,rfl⟩ t
  rw [Nat.mul_assoc]
  exact uniform lo hi _

end CollatzMarks.IntervalMap.Trial
