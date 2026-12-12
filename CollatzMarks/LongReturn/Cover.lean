import CollatzMarks.LongReturn.Sound
import CollatzMarks.LongReturn.Ends

/-! Restart with the unspent odd updates whenever a prefix has
covered its own cost. The additive slack is used only at the end. -/
namespace CollatzMarks.LongReturn

private theorem lift_trial {m d b k x : ℕ} (pos : 0<x) (res : x%3^(d+1)=b)
    (h : trial m d b 0 0=true) :
    ∃ y i a, i≤d+k ∧ Route x y i a ∧ enough m i a y := by
  have eq : x ≡ b [MOD 3^(d+1)] := by rw [←res];exact (Nat.mod_mod ..).symm
  obtain ⟨y,i,a,le,r,stop⟩ := trial_sound pos eq h
  exact ⟨y,i,a,by omega,r,by simpa using stop⟩

theorem covered {m d b k x : ℕ} (pos : 0<x) (res : x%3^(d+1)=b)
    (h : cover m k d b=true) :
    ∃ y i a, i≤d+k ∧ Route x y i a ∧ enough m i a y := by
  induction k generalizing b d with
  | zero => exact lift_trial pos res h
  | succ k ih =>
    rw [cover,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
    rcases h with found|⟨⟨first,second⟩,third⟩
    · exact lift_trial pos res found
    rw [show d+(k+1)=d+1+k by omega]
    have child : cover m k (d+1) (x%3^(d+1+1))=true := by
      rw [pow_succ 3 (d+1),Nat.mod_mul,res]
      rcases (by omega : x/3^(d+1)%3=0 ∨ x/3^(d+1)%3=1 ∨ x/3^(d+1)%3=2) with e|e|e
      · rw [e,mul_zero,add_zero];exact first
      · rw [e,mul_one];exact second
      rw [e,Nat.mul_comm (3^(d+1)) 2];exact third
    exact ih rfl child

theorem segment {x n : ℕ} (unit : x%3≠0) (pos : 0<n) :
    ∃ y i a, 0 < i ∧ i≤n ∧ Route x y i a ∧
      ((i=n ∧ 2*a≤5*i+3) ∨ (2*a≤5*i ∧ y%3≠0)) := by
  have h := checked pos
  rw [works,Bool.and_eq_true] at h
  have ok : cover (request n) 10 0 (x%3)=true := by
    rcases (by omega : x%3=1 ∨ x%3=2) with e|e <;> rw [e]
    · exact h.1
    · exact h.2
  obtain ⟨y,i,a,le,r,good⟩ := covered (d:=0) (x:=x) (by omega) rfl ok
  refine ⟨y,i,a,good.1,?_,r,?_⟩ <;> unfold enough request at good <;> split at good <;> omega

/-- Every unit destination admits any number of reverse odd steps.
For n odd updates the total halving cost is at most (5n+3)/2. -/
theorem route {x : ℕ} (unit : x%3≠0) (n : ℕ) :
    ∃ y a, Route x y n a ∧ 2*a≤5*n+3 := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases pos : 0<n
    · obtain ⟨y,i,a,go,le,r,stop|restart⟩ := segment unit pos
      · exact ⟨y,a,stop.1 ▸ r,by omega⟩
      obtain ⟨z,b,s,price⟩ := ih (n-i) (by omega) restart.2
      have joined := r.append s
      rw [Nat.add_sub_of_le le] at joined
      exact ⟨z,a+b,joined,by omega⟩
    rw [show n=0 by omega]
    exact ⟨x,0,Route.nil (by omega),by decide⟩

end CollatzMarks.LongReturn
