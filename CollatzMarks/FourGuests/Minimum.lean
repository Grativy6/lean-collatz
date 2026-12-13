import CollatzMarks.FourGuests.Digits

/-! Neither participant has a fixed time bound. Even the fastest
eligible visitor has to run an unbounded number of steps. -/
namespace CollatzMarks.FourGuests
open Beyond Reverse
variable {n k u v d : ℕ}

theorem Row.fast (c : Row n k u v) (high : 18≤k) (lim : d≤1) (tag : n%3^d≤1) :
    Visit n k d (guest n 2) (5*k-9) (2*k-4) ∧
      (∀ p j a, Visit n k d p j a → 5*k-9≤j) := by
  obtain ⟨rule,_,_⟩ := c.deep high lim tag
  constructor
  · rw [rule]
    unfold roster;split <;> simp [base]
  intro p j a visit
  rw [rule] at visit
  unfold roster at visit
  split at visit <;> simp [base] at visit <;> omega

theorem delayed (B : ℕ) :
    ∃ n>B, ∃ i>B,
      (∀ t, Clear n 1 t ↔ t < i) ∧
      (∀ t ≤ i, n≤(collatzStep^[t]) n) ∧
      (0<n-2 ∧ (collatzStep^[i]) (n-2)=(collatzStep^[i]) n ∧
        oddMoves (n-2) i=oddMoves n i) ∧
      (∀ p>0, p<n → ∀ j, (collatzStep^[j]) p=(collatzStep^[i]) n →
        oddMoves p j≤oddMoves n i+1 → B<j) := by
  let k := B+18
  have high : 18≤k := by unfold k;omega
  obtain ⟨_,_,_,seed⟩ := exists_row (k:=k) (by omega)
  obtain ⟨n,big,_,rem,_,u,v,c⟩ := seed.copy (by decide : 0<1) 0 1 B
  have tag : n%3^1≤1 := by norm_num at rem ⊢;omega
  obtain ⟨pos,_,go,paid,_⟩ := c.neighbour
  refine ⟨n,big,5*k+4,by unfold k;omega,c.first tag,c.no_drop,⟨pos,go,paid.trans c.now.2.symm⟩,?_⟩
  intro p hp low j hit fee
  have le := (c.fast high le_rfl tag).2 p j _ ⟨hp,low,hit,rfl,fee⟩
  unfold k at le
  omega

end CollatzMarks.FourGuests
