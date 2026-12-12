import CollatzMarks.Mirror.Loss

/-! A path to four cannot visit an odd value twice. Its product
accounts for every factor lost to the subtraction of one. -/
namespace CollatzMarks.Mirror
open Finset

private theorem small (a : ℕ) (h : a≤2) (i : ℕ) : (minusStep^[i]) a≤2 := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply',minusStep];split <;> omega

theorem no_loop {a t : ℕ} (hit : (minusStep^[t]) a=4)
    {j : ℕ} (pos : 0<j) : (minusStep^[j]) a≠a := by
  intro eq
  have loop : (minusStep^[j]) 4=4 := by
    rw [←hit,←Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,eq]
  obtain _|j := j
  · omega
  rw [Function.iterate_succ_apply] at loop
  have := small (minusStep 4) (by decide) j
  omega

theorem accounting {a t : ℕ} (hit : (minusStep^[t]) a=4) :
    ∃ s : Finset ℕ, (∀ x∈s, 3≤x ∧ x%2=1 ∧ ∃ i<t, (minusStep^[i]) a=x) ∧
      s.card=count a t ∧
      3^(count a t)*a*(∏ x ∈ s, (3*x-1)) = 2^(t-count a t)*4*(∏ x ∈ s, 3*x) := by
  induction t generalizing a with
  | zero =>
    simp only [Function.iterate_zero_apply] at hit
    exact ⟨∅,by simp,by simp [count],by simp [count,hit]⟩
  | succ t ih =>
    have large : 3≤a := by
      by_contra! lt
      have := small a (by omega) (t+1)
      omega
    have next := hit
    rw [Function.iterate_succ_apply] at next
    obtain ⟨s,sel,sz,eq⟩ := ih next
    have later (x : ℕ) (hx : x∈s) :
        3≤x ∧ x%2=1 ∧ ∃ i<t+1, (minusStep^[i]) a=x := by
      obtain ⟨lo,odd,i,lt,e⟩ := sel x hx
      exact ⟨lo,odd,i+1,by omega,by rw [Function.iterate_succ_apply,e]⟩
    have bound := count_le (minusStep a) t
    rw [count]
    by_cases h : a%2=0
    · rw [oddUpdate,if_pos h,zero_add,
        show t+1-count (minusStep a) t=t-count (minusStep a) t+1 by omega,pow_succ]
      refine ⟨s,later,sz,?_⟩
      have e : 2*minusStep a=a := by rw [minusStep,if_pos h];omega
      calc
        _ = 2*(3^count (minusStep a) t*minusStep a*(∏ x ∈ s, (3*x-1))) := by
            rw [show 2*(3^count (minusStep a) t*minusStep a*(∏ x ∈ s, (3*x-1)))=
              3^count (minusStep a) t*(2*minusStep a)*(∏ x ∈ s, (3*x-1)) by ring,e]
        _ = _ := by rw [eq];ring
    · have fresh : a∉s := by
        intro same
        obtain ⟨_,_,i,_,e⟩ := sel a same
        exact no_loop hit (Nat.succ_pos i) (by rw [Function.iterate_succ_apply,e])
      rw [oddUpdate,if_neg h,Nat.add_comm 1,Nat.add_sub_add_right]
      refine ⟨insert a s,?_,by rw [card_insert_of_notMem fresh,sz],?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact ⟨large,by omega,0,Nat.succ_pos _,rfl⟩
        exact later x hx
      rw [prod_insert fresh,prod_insert fresh,pow_succ]
      have val : 3*a-1=minusStep a := (if_neg h).symm
      calc
        _ = 3*a*(3^count (minusStep a) t*minusStep a*(∏ x ∈ s, (3*x-1))) := by rw [val];ring
        _ = _ := by rw [eq];ring

theorem distortion {a t : ℕ} (hit : (minusStep^[t]) a=4) :
    (3^(count a t)*a)^6 ≤ (2*count a t+1)*(2^(t-count a t)*4)^6 := by
  obtain ⟨s,ok,sz,eq⟩ := accounting hit
  have le := loss s fun x hx => ⟨(ok x hx).1,(ok x hx).2.1⟩
  rw [sz] at le
  have pos : 0 < ∏ x ∈ s, (3*x-1) := by
    apply Nat.pos_of_ne_zero
    apply Finset.prod_ne_zero_iff.mpr
    intro x hx
    have := (ok x hx).1
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (∏ x ∈ s, (3*x-1))^6 from Nat.pow_pos pos)
  rw [← mul_pow,eq,mul_pow]
  calc
    _ ≤ (2^(t-count a t)*4)^6*((2*count a t+1)*(∏ x ∈ s, (3*x-1))^6) :=
        Nat.mul_le_mul_left _ le
    _ = _ := by ring

end CollatzMarks.Mirror
