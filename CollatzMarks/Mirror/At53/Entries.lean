import CollatzMarks.Mirror.At53.Backward


/-! The complete set of possible entries to the last 48 odd updates
in a short enough time. -/
namespace CollatzMarks.Mirror.At53
open Reverse Seventeen

def entry (j t x : ℕ) : Prop :=
  (t=112 ∧ x=partner j) ∨ (t=113 ∧ x=2*partner j+1) ∨
  (t=114 ∧ (x=4*partner j+1 ∨ x=4*partner j+3))

theorem entries {j t x : ℕ} (odd : x%2=1)
    (go : (collatzStep^[t]) x=target j) (bill : oddMoves x t=48) (le : t≤114) :
    entry j t x := by
  obtain ⟨c,cap,eq⟩ := padded_entries go bill le
  have low : 112≤t := by
    by_contra! no
    have div := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3≤114-t)) x
    have rem : partner j%2=1 := by unfold partner;norm_num;omega
    norm_num at div
    omega
  unfold entry
  interval_cases t <;> norm_num at eq ⊢ <;> omega

/-- Translate by a multiple of twice the halving stride to keep every parity. -/
private theorem shift {x t k z : ℕ} (go : (collatzStep^[t]) x=z)
    (bill : oddMoves x t=k) (v : ℕ) :
    (collatzStep^[t]) (x+2^(t-k)*(2*v))=z+3^k*(2*v) ∧
      oddMoves (x+2^(t-k)*(2*v)) t=k := by
  induction t generalizing x k v with
  | zero =>
    rw [oddMoves] at bill
    simp [←bill,←go,oddMoves]
  | succ t ih =>
    let u := 2^(t+1-k)*(2*v)
    have eq : oddUpdate (x+u)=oddUpdate x := by
      have even := dvd_mul_of_dvd_right (dvd_mul_right 2 v) (2^(t+1-k))
      unfold oddUpdate u;split_ifs <;> omega
    rw [Function.iterate_succ_apply] at go
    have leading (y : ℕ) : oddMoves y (t+1)=oddUpdate y+oddMoves (collatzStep y) t := by
      rw [Nat.add_comm t 1,oddMoves_add];simp [oddMoves]
    rw [leading] at bill
    change (collatzStep^[t+1]) (x+u)=_ ∧ oddMoves (x+u) (t+1)=_
    rw [leading,eq,Function.iterate_succ_apply]
    by_cases e : x%2=0
    · have pay : oddUpdate x=0 := if_pos e
      rw [pay,zero_add] at bill ⊢
      have enough : k≤t := bill.symm.le.trans (moves_le _ _)
      have bump : collatzStep (x+u)=collatzStep x+2^(t-k)*(2*v) := by
        unfold u
        rw [show t+1-k=t-k+1 by omega,pow_succ',Nat.mul_assoc]
        simp only [collatzStep,Nat.even_iff]
        split_ifs <;> omega
      rw [bump]
      exact ih go bill v
    obtain _|k := k
    · rw [show oddUpdate x=1 from if_neg e] at bill;omega
    have pay : oddUpdate x=1 := if_neg e
    rw [pay] at bill ⊢
    have bump : collatzStep (x+u)=collatzStep x+2^(t-k)*(2*(3*v)) := by
      unfold u
      simp only [Nat.add_sub_add_right,collatzStep,Nat.even_iff]
      have even := dvd_mul_of_dvd_right (dvd_mul_right 2 v) (2^(t-k))
      rw [if_neg (by omega),if_neg e]
      ring
    obtain ⟨hit,ct⟩ := ih go (by omega : oddMoves (collatzStep x) t=k) (3*v)
    rw [bump,hit,ct,pow_succ]
    exact ⟨by ring,by omega⟩

set_option maxRecDepth 6000 in
theorem lift_entry {j t x : ℕ} (h : entry j t x) :
    (collatzStep^[t]) x=target j ∧ oddMoves x t=48 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
  · rw [show partner j=20580775643620311039+2^(112-48)*(2*(2*j)) by unfold partner;ring]
    exact shift (k:=48) (t:=112) (z:=88994310448228316789144) (x:=20580775643620311039)
      (by decide +kernel) (by decide +kernel) (2*j)
  · exact second_tail j
  · rw [show 4*partner j+1=82323102574481244157+2^(114-48)*(2*(2*j)) by unfold partner;ring]
    exact shift (k:=48) (t:=114) (z:=88994310448228316789144) (x:=82323102574481244157)
      (by decide +kernel) (by decide +kernel) (2*j)
  · rw [show 4*partner j+3=82323102574481244159+2^(114-48)*(2*(2*j)) by unfold partner;ring]
    exact shift (k:=48) (t:=114) (z:=88994310448228316789144) (x:=82323102574481244159)
      (by decide +kernel) (by decide +kernel) (2*j)

end CollatzMarks.Mirror.At53
