import CollatzMarks.Cluster.Minimum
import CollatzMarks.Origin

/-! Rank at least two. If the least sender is a multiple of three,
the runner-up is the cheapest sender prime to three. At the first
single-even exit this recovers Origin.decode from an extremal property. -/
namespace CollatzMarks.Cluster

open Origin
open private peel_pow from CollatzMarks.Origin

def second (w : ℕ) := source w (2*rank w-3)

theorem next_clock (w : ℕ) :
    jump (second w)=w ∧ index (second w)=2*rank w-3 := round_trip (Nat.sub_le _ _)

theorem second_formula {w : ℕ} (hi : 2≤rank w) :
    second w+1=2^(rank w-2)*(3*core w) := by
  rw [second,source_succ,show (2*rank w-3)/2=rank w-2 by omega,
    show remaining w (2*rank w-3)=1 by unfold remaining;omega,pow_one]

theorem second_unit {w : ℕ} (hi : 2≤rank w) : second w%3=2 := by
  have h := second_formula hi
  rw [Nat.mul_left_comm] at h
  omega

theorem next_lower {w n : ℕ} (hi : 2≤rank w) (eq : jump n=w)
    (different : n≠least w) : second w≤n := by
  let t := index n
  have cap : t≤2*rank w := bound ⟨eq,rfl⟩
  have ne : t≠2*rank w-1 := mt (minimum_iff eq).mpr different
  have exactN : n+1=2^(t/2)*(3^remaining w t*core w) := by
    have s : source w t=n := by rw [←eq];exact back n
    exact (congrArg (·+1) s.symm).trans (source_succ w t)
  suffices second w+1 ≤ n+1 by omega
  rw [second_formula hi,exactN,←Nat.mul_assoc,←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  cases d : remaining w t with
  | zero =>
    have e : t/2=rank w-2+2 := by unfold remaining at d;omega
    rw [e,pow_add,pow_zero,mul_one]
    exact Nat.mul_le_mul_left _ (by decide)
  | succ k =>
    have e : rank w-2≤t/2+k := by unfold remaining at d;omega
    rw [pow_succ,←Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    calc
      _ ≤ 2^(t/2+k) := Nat.pow_le_pow_right (by decide) e
      _ ≤ _ := by rw [pow_add];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

/-- Smallest source prime to three whenever there is one. At a
singleton with no such source this returns the singleton itself. -/
def best (w : ℕ) :=
  if least w%3≠0 then least w else if rank w=1 then source w 2 else second w

theorem cheapest {w : ℕ} (hi : 2≤rank w) :
    jump (best w)=w ∧ best w%3≠0 ∧
    ∀ n, jump n=w → n%3≠0 → best w≤n := by
  unfold best
  split
  · rename_i h
    exact ⟨(chosen w).1,h,fun _ eq _ => lower eq⟩
  · rename_i h
    rw [if_neg (by omega : rank w≠1)]
    exact ⟨(next_clock w).1,by have := second_unit hi;omega,fun n eq unit =>
      next_lower hi eq (by intro ne;rw [ne] at unit;omega)⟩

theorem best_jump (w : ℕ) : jump (best w)=w := by
  unfold best
  split
  · exact (chosen w).1
  · split
    · exact (round_trip (by omega : 2≤2*rank w)).1
    · exact (next_clock w).1

theorem best_unit {n w : ℕ} (eq : jump n=w) (unit : n%3≠0) :
    best w%3≠0 ∧ best w≤n := by
  by_cases large : 2≤rank w
  · obtain ⟨_,good,ok⟩ := cheapest large
    exact ⟨good,ok n eq unit⟩
  have cap := bound (n:=n) ⟨eq,rfl⟩
  have orig : source w (index n) = n := by rw [←eq]; exact back n
  have low := formula w
  have x := source_succ w 2
  have h := source_succ w (index n)
  rw [orig] at h
  have pos := core_pos w
  unfold best
  split
  · exact ⟨by assumption,lower eq⟩
  · have neq : rank w≠0 := by
      intro z
      rw [z] at cap low
      rw [remaining,z,show index n=0 by omega] at h
      norm_num at h low
      omega
    rw [if_pos (by omega : rank w=1)]
    have hi : rank w=1 := by omega
    rw [hi] at low
    rw [remaining,hi] at h x
    norm_num at low x
    have range : index n=0 ∨ index n=1 ∨ index n=2 := by omega
    rcases range with k|k|k <;> rw [k] at h <;> norm_num at h <;> omega

theorem factors_exit (q : ℕ) :
    rank (27*q+20)=(peel (4*q+3)).1+3 ∧ core (27*q+20)=(peel (4*q+3)).2 := by
  obtain ⟨fac,unit⟩ := peel_spec (show 0<4*q+3 by omega)
  have e : 4*(27*q+20)+1=3^((peel (4*q+3)).1+3)*(peel (4*q+3)).2 := by
    rw [pow_add,Nat.mul_right_comm,←fac]
    ring
  rw [rank,core,e,peel_pow unit]
  exact ⟨rfl,rfl⟩

theorem best_exit (q : ℕ) :
    let p := peel (4*q+3)
    let c := 2^p.1*p.2
    best (27*q+20)=if c%3=2 then 4*c-1 else 6*c-1 := by
  obtain ⟨a,b⟩ := factors_exit q
  have e := formula (27*q+20)
  have f := second_formula (w:=27*q+20) (by omega)
  rw [a,b,Nat.add_sub_assoc (by decide : 1≤3),pow_add,Nat.mul_right_comm] at e
  rw [a,b,Nat.add_sub_assoc (by decide : 2≤3),pow_add] at f
  have h := (peel_spec (show 0<4*q+3 by omega)).2
  have m : (2^(peel (4*q+3)).1*(peel (4*q+3)).2)%3≠0 := by
    intro zero
    exact h (Nat.mod_eq_zero_of_dvd (((by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left
      (Nat.dvd_of_mod_eq_zero zero)))
  rw [show 2^(peel (4*q+3)).1*2^(3-2)*(3*(peel (4*q+3)).2) =
    6*(2^(peel (4*q+3)).1*(peel (4*q+3)).2) by ring] at f
  norm_num at e
  dsimp only
  unfold best
  rw [if_neg (by omega : rank (27*q+20)≠1)]
  split_ifs <;> omega

theorem recovered {n r q : ℕ} (src : Source q n r) : best (27*q+20)=n := by
  have d := Origin.unique src
  unfold Origin.decode reconstruct at d
  dsimp only at d
  rw [best_exit]
  split at d
  · rename_i h
    rw [if_pos h]
    exact (Prod.mk.inj (Option.some.inj d)).1
  · rename_i h
    split at d
    · contradiction
    · rw [if_neg h]
      exact (Prod.mk.inj (Option.some.inj d)).1

theorem price {q n r : ℕ} (src : Source q n r) :
    jump n=27*q+20 ∧ n%3≠0 ∧
    ∀ x, jump x=27*q+20 → x%3≠0 → n≤x := by
  have h := cheapest (w:=27*q+20) (by have := (factors_exit q).1;omega)
  rwa [recovered src] at h

end CollatzMarks.Cluster
