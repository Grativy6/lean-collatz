import CollatzMarks.MinusFive.Next

/-! The quarter is below n exactly through eleven repeats.
Its odd predecessor, when admissible, fits through twenty-one.
After that the predecessor has no smaller ancestors either. -/
namespace CollatzMarks.MinusFive
open Beyond Reverse Entrance
variable {k n d u : ℕ}

theorem quarter (src : n+5=2^(3*k)*u) (big : 10≤k) (par : u%4=1) (tag : n%3^d≤1) :
    (collatzStep^[5*k+2]) n=turn n k/4 ∧ oddMoves n (5*k+2)=2*k ∧
    turn n k=4*(turn n k/4) ∧ (turn n k/4)%9=1 := by
  obtain ⟨line,endtag⟩ := turn_line (by omega) src
  have mult := dvd_mul_of_dvd_left (dvd_pow_self 9 (by omega : k≠0)) u
  have first := after_one src big (by omega) tag
  rw [show 5*k+2=5*k+1+1 by omega,oddMoves,first.2.1,first.1,oddUpdate,
    if_pos (by omega),Function.iterate_succ_apply',first.1,collatzStep,
    if_pos (by rw [Nat.even_iff];omega)]
  omega

private theorem fits {a : ℕ} (eq : a=4 ∨ a=12) (src : n+5=2^(3*k)*u)
    (big : 10≤k) (before : k≤(if a=4 then 11 else 21)) : turn n k<a*n := by
  have line := (turn_line (by omega) src).1
  have live : u>0 := by by_contra! zero;rw [show u=0 by omega,Nat.mul_zero] at src;omega
  rw [pow_mul,show 2^3=8 by decide] at src
  have rat : 9^k+5*a<a*8^k := by
    clear * - eq big before
    rcases eq with rfl|rfl <;> norm_num at before <;> interval_cases k <;> decide +kernel
  have le := Nat.mul_lt_mul_of_pos_right rat live
  rw [Nat.add_mul,Nat.mul_assoc a,←src,Nat.mul_add] at le
  rcases eq with rfl|rfl <;> omega

private theorem gain {a : ℕ} (eq : a=4 ∨ a=12) (src : n+5=2^(3*k)*u)
    (big : 10≤k) (after : (if a=4 then 11 else 21)<k) :
    a*n+4≤turn n k := by
  have line := (turn_line (by omega) src).1
  rw [pow_mul,show 2^3=8 by decide] at src
  have rat : a*8^k≤9^k := by
    let t := if a=4 then 12 else 22
    have early : a*8^t≤9^t := by unfold t;rcases eq with rfl|rfl <;> decide +kernel
    have le : t≤k := by unfold t;split_ifs at * <;> omega
    clear * - early le t
    induction k,le using Nat.le_induction with
    | base => exact early
    | succ k _ ih =>
      rw [pow_succ 8,pow_succ 9,←Nat.mul_assoc]
      exact Nat.mul_le_mul ih (by decide)
  have le := Nat.mul_le_mul_right u rat
  rw [Nat.mul_assoc,←src,Nat.mul_add] at le
  rcases eq with rfl|rfl <;> omega

theorem even_side (src : n+5=2^(3*k)*u) (big : 10≤k) (par : u%4=1) (tag : n%3^d≤1) :
    ¬Clear n d (5*k+2) ↔ k≤11 ∨ (k≤21 ∧ u%8=5) := by
  obtain ⟨go,fee,eq,mark⟩ := quarter src big par tag
  obtain ⟨atOne,cost,_,earlier⟩ := after_one src big (by omega) tag
  have residue := (turn_line (by omega) src).2
  have tall := high (by omega) src
  change n<turn n k at tall
  rw [clear_iff,go,fee,not_not]
  rw [clear_iff,atOne,cost] at earlier
  by_cases low : k≤11
  · have edge := fits (a:=4) (.inl rfl) src big low
    exact iff_of_true (Halving.direct (by omega) (by omega)) (.inl low)
  have held := gain (a:=4) (.inl rfl) src big (by simpa using Nat.lt_of_not_ge low)
  constructor
  · rintro ⟨p,hp,lt,t,hit,paid⟩
    cases t with
    | zero => rw [Function.iterate_zero_apply] at hit;omega
    | succ j =>
      rw [Function.iterate_succ_apply',collatzStep] at hit
      rw [oddMoves] at paid
      split at hit
      · rename_i ev
        rw [Nat.even_iff] at ev
        exact (earlier ⟨p,hp,lt,j,by omega,by omega⟩).elim
      rename_i ne
      rw [Nat.even_iff] at ne
      right
      refine ⟨?_,by omega⟩
      by_contra! late
      have height := gain (a:=12) (.inr rfl) src big late
      have no := Beyond.no_three (by omega : 3∣(collatzStep^[j]) p)
        (by omega : n≤(collatzStep^[j]) p) (d:=2*k+d)
      exact no ⟨p,hp,lt,j,rfl,by omega⟩
  rintro (h|⟨early,r⟩)
  · contradiction
  have cheap := fits (a:=12) (.inr rfl) src big early
  let v := turn n k/4/3
  refine ⟨v,by unfold v;omega,by unfold v;omega,1,?_,(Mirror.moves_le ..).trans (by omega)⟩
  rw [Function.iterate_one,collatzStep,if_neg (by rw [Nat.even_iff];unfold v;omega)]
  unfold v;omega

theorem second (src : n+5=2^(3*k)*u) (big : 10≤k) (odd : u%2=1) (tag : n%3^d≤1) :
    ¬Clear n d (5*k+2) ↔ (k≤11 ∧ u%4=1) ∨ (k≤21 ∧ u%8=5) := by
  rcases (by omega : u%4=1 ∨ u%4=3) with even|rise
  · rw [even_side src big even tag,and_iff_left even]
  exact iff_of_false (not_not.mpr (odd_side src big rise tag)) (by omega)

end CollatzMarks.MinusFive
