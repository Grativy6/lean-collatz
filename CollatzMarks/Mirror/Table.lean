import CollatzMarks.Mirror.First

/-! To exclude every suffix with eighteen odd moves and at most
35 halvings, pad with leading doublings on the negative side. Only
647 possible magnitudes remain. This is a finite kernel calculation. -/
namespace CollatzMarks.Mirror
open Reverse

theorem double (a d : ℕ) :
    (minusStep^[d]) (2^d*a)=a ∧ ∀ t, count (2^d*a) (d+t)=count a t := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : minusStep (2*(2^d*a))=2^d*a := by simp [minusStep]
    rw [pow_succ',Nat.mul_assoc,Function.iterate_succ_apply,h]
    refine ⟨ih.1,fun t => ?_⟩
    rw [Nat.succ_add,count,h,ih.2]
    simp [oddUpdate]

theorem pad {a t h : ℕ} (hit : (minusStep^[t]) a=4) (ct : count a t=18)
    (le : t≤18+h) :
    ∃ b, (minusStep^[18+h]) b=4 ∧ count b (18+h)=18 := by
  let d := 18+h-t
  refine ⟨2^d*a,?_⟩
  have eq : 18+h=d+t := (Nat.sub_add_cancel le).symm
  rw [eq,Nat.add_comm d,Function.iterate_add_apply,(double a d).1,Nat.add_comm t,
    (double a d).2]
  exact ⟨hit,ct⟩

private def ruleOut : ℕ → Bool
  | 0 => true
  | b+1 => decide ((minusStep^[53]) (b+1)≠4 ∨ count (b+1) 53≠18) && ruleOut b

private theorem correct {n : ℕ} (ok : ruleOut n=true) :
    ∀ b≤n, (minusStep^[53]) b=4 → count b 53≠18 := by
  induction n with
  | zero =>
    intro b le
    rw [show b=0 by omega]
    decide +kernel
  | succ n ih =>
    rw [ruleOut,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro b lo hit
    by_cases e : b=n+1
    · rw [e] at hit ⊢
      exact ok.1.resolve_left (not_not.mpr hit)
    exact ih ok.2 b (by omega) hit

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
private theorem table : ruleOut 647=true := by decide +kernel

theorem tiny {a t : ℕ} (hit : (minusStep^[t]) a=4) (ct : count a t=18) :
    4*a≤2^(t-18) := by
  have pay := distortion hit
  rw [ct] at pay
  by_contra! bad
  let h := t-18
  have l : (2^h*3^18)^6<(4*a*3^18)^6 :=
    Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_right bad (by decide)) (by decide)
  have no : (2^h*3^18)^6 < (2^h*3^18)^6 := by
    calc
      _ < (4*a*3^18)^6 := l
      _ = 4^6*(3^18*a)^6 := by ring
      _ ≤ 4^6*((2*18+1)*(2^h*4)^6) := Nat.mul_le_mul_left _ pay
      _ = (4^6*37*4^6)*(2^h)^6 := by ring
      _ ≤ (3^18)^6*(2^h)^6 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  exact (lt_irrefl _ no)

theorem min_time {a t : ℕ} (hit : (minusStep^[t]) a=4) (ct : count a t=18) :
    54≤t := by
  by_contra! low
  obtain ⟨b,goal,cnt⟩ := pad (h:=35) hit ct (by omega)
  have le := distortion goal
  rw [cnt] at le
  have cap : b≤647 := by
    by_contra! over
    have h : (3^18*648)^6 ≤ (2*18+1)*(2^(18+35-18)*4)^6 :=
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ over) 6).trans le
    exact (by decide +kernel : ¬(3^18*648)^6 ≤ (2*18+1)*(2^(18+35-18)*4)^6) h
  exact correct table b cap goal cnt

theorem attains : (minusStep^[54]) 727=4 ∧ count 727 54=18 := by decide +kernel

end CollatzMarks.Mirror
