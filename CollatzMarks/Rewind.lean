import CollatzMarks.Roll.Directed
import CollatzMarks.Trade

/-! Undo the entire odd part of a swap in one comparison with the
original start. The companion depends on the entry alone. -/

namespace CollatzMarks.Rewind
open Roll RunPair Origin
open private reachable from CollatzMarks.Thin

/-- The equation forces all t inputs on the shortcut clock to be odd.
Each such move costs exactly two steps on the ordinary clock. -/
theorem through_odds {x y t : ℕ} (balance : 2^t*(y+1)=3^t*(x+1)) :
    (collatzStep^[2*t]) x=y := by
  induction t generalizing x with
  | zero => simp at balance;simpa using balance.symm
  | succ t ih =>
    have odd : x%2=1 := by
      have dv : 2 ∣ 3^(t+1)*(x+1) :=
        balance ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero t)) _
      have := ((by decide : Nat.Coprime 2 3).pow_right (t+1)).dvd_of_dvd_mul_left dv
      omega
    have step : (collatzStep^[2]) x+1=(3*(x+1))/2 := by
      change collatzStep (collatzStep x)+1=_
      simp only [collatzStep,Nat.even_iff]
      split_ifs <;> omega
    rw [Nat.mul_succ,Function.iterate_add_apply]
    apply ih
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [←Nat.mul_assoc,←pow_succ',balance,Nat.mul_left_comm,step,
      show 2*(3*(x+1)/2)=3*(x+1) by omega,pow_succ,Nat.mul_assoc]

/-- A run ending at 4w+2 needs one halving and one odd shortcut
to reach the swapped right side. -/
private theorem finish {x w t : ℕ} (h : 2^t*(4*w+3)=3^t*(x+1)) :
    (collatzStep^[2*t+3]) x=right w := by
  have hit := through_odds (y:=4*w+2) h
  rw [Nat.add_comm,Function.iterate_add_apply,hit]
  change collatzStep (collatzStep (collatzStep (4*w+2)))=_
  rw [show collatzStep (4*w+2)=2*w+1 by rw [collatzStep,if_pos (by rw [Nat.even_iff];omega)];omega]
  exact Trade.parent_hit w

theorem first {a s u w : ℕ} (h : 27*a+9=2^s*u) (exit : 3^s*u=12*w+9) :
    (collatzStep^[2*s+5]) (6*a+1)=right w := by
  rw [show 2*s+5=2*(s+1)+3 by omega]
  apply finish
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
  calc
    _ = 2^(s+1)*(12*w+9) := by ring
    _ = 2*3^s*(27*a+9) := by rw [←exit,h,pow_succ];ring
    _ = _ := by rw [pow_succ];ring

theorem second {a s u w : ℕ} (h : 81*a+51=2^s*u) (exit : 3^s*u=12*w+9) :
    (collatzStep^[2*s+3]) (27*a+16)=right w := by
  apply finish
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
  calc
    _ = 2^s*(12*w+9) := by ring
    _ = 3^s*(81*a+51) := by rw [←exit,h];ring
    _ = _ := by ring

theorem first_size {n r a : ℕ} (src : Source (16*a+4) n r) :
    6*a+1<n ↔ r≤9 := by
  obtain ⟨_,u,raw,origin⟩ := src
  have h : 3^r*(n+1)=2^(r+2)*(64*a+19) := by
    rw [origin,show 64*a+19=3^r*u by omega];ring
  constructor
  · intro lt
    by_contra! large
    obtain ⟨t,rfl⟩ : ∃ t, r=10+t := ⟨r-10,by omega⟩
    have e : 3^t*(59049*(n+1))=2^t*(4096*(64*a+19)) := by
      rw [pow_add,show 10+t+2=12+t by omega,pow_add] at h
      rw [Nat.mul_left_comm,Nat.mul_left_comm (2^t)]
      rw [Nat.mul_assoc,Nat.mul_assoc (2^_)] at h
      exact h
    have le := Nat.mul_le_mul_right (59049*(n+1)) (Nat.pow_le_pow_left (by decide : 2≤3) t)
    rw [e] at le
    have := Nat.le_of_mul_le_mul_left le (Nat.two_pow_pos _)
    omega
  · intro small
    interval_cases r <;> norm_num at h <;> omega

theorem second_size {n r a : ℕ} (src : Source (32*a+19) n r) :
    27*a+16<n ↔ r≤7 := by
  obtain ⟨_,u,raw,origin⟩ := src
  have h : 3^r*(n+1)=2^(r+2)*(128*a+79) := by
    rw [origin,show 128*a+79=3^r*u by omega];ring
  constructor
  · intro lt
    by_contra! large
    obtain ⟨t,rfl⟩ : ∃ t, r=8+t := ⟨r-8,by omega⟩
    have e : 3^t*(6561*(n+1))=2^t*(1024*(128*a+79)) := by
      rw [pow_add,show 8+t+2=10+t by omega,pow_add] at h
      rw [Nat.mul_left_comm,Nat.mul_left_comm (2^t)]
      rw [Nat.mul_assoc,Nat.mul_assoc (2^_)] at h
      exact h
    have le := Nat.mul_le_mul_right (6561*(n+1)) (Nat.pow_le_pow_left (by decide : 2≤3) t)
    rw [e] at le
    have := Nat.le_of_mul_le_mul_left le (Nat.two_pow_pos _)
    omega
  · intro small
    interval_cases r <;> norm_num at h <;> omega

theorem recover {n q r w d x t : ℕ} (src : Source q n r)
    (swap : Swap q d w) (small : x<n) (unit : x%3≠0)
    (hit : (collatzStep^[t]) x=right w) :
    Settled n := by
  obtain ⟨i,hi⟩ := reachable n (r+3)
  have start := (Origin.replay (unique src)).2.2.2.1
  refine Or.inr ⟨x,small,unit,d+i,t,?_⟩
  rw [Function.iterate_add_apply,hi,start,hit]
  exact swap.1

theorem first_family {n r a : ℕ} (src : Source (16*a+4) n r) (small : r≤9) :
    Settled n := by
  obtain ⟨s,u,fac,_,hit|⟨w,h,swap⟩⟩ := (first_entry a).exit
  · obtain ⟨ph,_,_,l,k⟩ := Origin.replay (unique src)
    have hn : n%4=3 := by unfold phase at ph;omega
    exact after_single hn l k hit.2
  · exact recover src swap ((first_size src).mpr small) (by omega) (first fac h)

theorem second_family {n r a : ℕ} (src : Source (32*a+19) n r) (small : r≤7) :
    Settled n := by
  obtain ⟨s,u,fac,_,hit|⟨w,h,swap⟩⟩ := (second_entry a).exit
  · obtain ⟨ph,_,_,l,k⟩ := Origin.replay (unique src)
    have hn : n%4=3 := by unfold phase at ph;omega
    exact after_single hn l k hit.2
  · exact recover src swap ((second_size src).mpr small) (by omega) (second fac h)

/-- The second entry with an immediate swap has a second consecutive
odd preimage. That extra step is exactly what cost thirteen needs. -/
theorem immediate {n r a : ℕ} (src : Source (128*a+83) n r) (small : r≤9) :
    Settled n := by
  have low : 36*a+23<n := by
    obtain ⟨_,u,raw,origin⟩ := src
    have h : 3^r*(n+1)=2^(r+2)*(512*a+335) := by
      rw [origin,show 512*a+335=3^r*u by omega];ring
    interval_cases r <;> norm_num at h <;> omega
  have hit : (collatzStep^[4]) (36*a+23)=right (27*a+17) := by
    have st : (collatzStep^[2]) (36*a+23)=2*(27*a+17)+1 := by
      change collatzStep (collatzStep (36*a+23))=_
      simp only [collatzStep,Nat.even_iff]
      split_ifs <;> omega
    rw [show 4=2+2 by decide,Function.iterate_add_apply,st,Trade.parent_hit]
  exact recover src (swap_ten a) low (by omega) hit

/-- A successful exit of the two offset families, narrowed to the
original odd count. No bound on the second run enters this filter. -/
def unresolved (q r : ℕ) :=
  (q%16=4 → 10≤r) ∧ (q%32=19 → 8≤r) ∧ (q%128=83 → 10≤r)
instance (q r : ℕ) : Decidable (unresolved q r) := by unfold unresolved;infer_instance

open private unsettled from CollatzMarks.Trade
theorem necessary {n q r : ℕ} (fail : LeastUnitFailure n) (src : Source q n r) :
    unresolved q r := by
  refine ⟨?_,?_,?_⟩
  · intro h
    obtain ⟨a,rfl⟩ : ∃ a, q=16*a+4 := ⟨q/16,by omega⟩
    exact lt_of_not_ge (fun small => unsettled fail (first_family src small))
  · intro h
    obtain ⟨a,rfl⟩ : ∃ a, q=32*a+19 := ⟨q/32,by omega⟩
    exact lt_of_not_ge (fun small => unsettled fail (second_family src small))
  · intro h
    obtain ⟨a,rfl⟩ : ∃ a, q=128*a+83 := ⟨q/128,by omega⟩
    exact lt_of_not_ge (fun small => unsettled fail (immediate src small))

/-- All three lower bounds are necessary for a least failing unit.
The short branches already overlap the old test. -/
theorem position {n q r : ℕ} (fail : LeastUnitFailure n) (src : Source q n r) :
    (q%16=4 → q%59049=44286) ∧
    (q%32=19 → q%6561=4920 ) := by
  obtain ⟨ha,hb,_⟩ := necessary fail src
  obtain ⟨_,u,eq,_⟩ := src
  constructor
  · intro h
    have div : 59049 ∣ 4*q+3 := by rw [eq];exact (pow_dvd_pow 3 (ha h)).trans (dvd_mul_right _ _)
    omega
  · intro h
    have div : 6561 ∣ 4*q+3 := by rw [eq];exact (pow_dvd_pow 3 (hb h)).trans (dvd_mul_right _ _)
    omega

end CollatzMarks.Rewind
