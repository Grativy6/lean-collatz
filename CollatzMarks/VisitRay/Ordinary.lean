import CollatzMarks.MovingCut.Exit

/-! Transport an arbitrary ordinary Collatz path. Keeping an
even shift at the endpoint lets us undo the shift even when
the final update is odd and has not yet been halved. -/
namespace CollatzMarks.VisitRay
open Reverse
variable {p j x y u : ℕ}

def halves (p j : ℕ) := j - oddMoves p j

theorem counts (p j : ℕ) : oddMoves p j + halves p j = j := by
  apply Nat.add_sub_of_le
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [oddMoves, oddUpdate]; split <;> omega

theorem halve (e : (collatzStep^[j]) p%2=0) :
    (collatzStep^[j+1]) p=(collatzStep^[j]) p/2 ∧
    oddMoves p (j+1)=oddMoves p j ∧ halves p (j+1)=halves p j+1 := by
  have h := counts p j
  have k := counts p (j+1)
  rw [Function.iterate_succ_apply',collatzStep,if_pos (Nat.even_iff.mpr e)]
  rw [oddMoves,oddUpdate,if_pos e] at k ⊢
  omega

theorem triple (o : (collatzStep^[j]) p%2≠0) :
    (collatzStep^[j+1]) p=3*((collatzStep^[j]) p)+1 ∧
    oddMoves p (j+1)=oddMoves p j+1 ∧ halves p (j+1)=halves p j := by
  have h := counts p j
  have k := counts p (j+1)
  rw [Function.iterate_succ_apply',collatzStep,if_neg (mt Nat.even_iff.mp o)]
  rw [oddMoves,oddUpdate,if_neg o] at k ⊢
  omega

theorem push (p j : ℕ) (even : 2 ∣ u) :
    (collatzStep^[j]) (p+2^halves p j*u)=(collatzStep^[j]) p+3^oddMoves p j*u ∧
    oddMoves (p+2^halves p j*u) j=oddMoves p j := by
  induction j generalizing u with
  | zero => simp [halves,oddMoves]
  | succ j ih =>
    by_cases e : (collatzStep^[j]) p%2=0
    · obtain ⟨step,fee,hs⟩ := halve e
      rw [step,fee,hs,pow_succ,Nat.mul_assoc]
      obtain ⟨base,cost⟩ := ih (dvd_mul_right 2 u)
      have par : (collatzStep^[j]) (p+2^halves p j*(2*u))%2=0 := by
        rw [base, Nat.mul_left_comm (3^_)]; omega
      rw [(halve par).1,(halve par).2.1,base,cost,Nat.mul_left_comm (3^_)]
      omega
    obtain ⟨step,fee,hs⟩ := triple e
    obtain ⟨base,cost⟩ := ih even
    have par : (collatzStep^[j]) (p+2^halves p j*u)%2≠0 := by
      have := dvd_mul_of_dvd_right even (3^oddMoves p j)
      rw [base];omega
    rw [step,fee,hs,(triple par).1,(triple par).2.1,base,cost,pow_succ]
    exact ⟨by ring,rfl⟩

theorem pull (even : 2 ∣ u) (pos : 0 < y)
    (go : (collatzStep^[j]) p=y+3^oddMoves p j*u) :
    ∃ x, p=x+2^halves p j*u ∧ (collatzStep^[j]) x=y ∧ oddMoves x j=oddMoves p j := by
  induction j generalizing u y with
  | zero => exact ⟨y,by simpa [halves,oddMoves] using go,rfl,rfl⟩
  | succ j ih =>
    by_cases e : (collatzStep^[j]) p%2=0
    · obtain ⟨step,fee,hs⟩ := halve e
      rw [step,fee] at go
      have prior : (collatzStep^[j]) p=2*y+3^oddMoves p j*(2*u) := by
        rw [Nat.mul_left_comm];omega
      obtain ⟨x,base,hit,cost⟩ := ih (dvd_mul_right 2 u) (by omega : 0<2*y) prior
      have par : (collatzStep^[j]) x%2=0 := by omega
      exact ⟨x,by rw [hs,pow_succ,Nat.mul_assoc];exact base,by rw [(halve par).1,hit];omega,
        by rw [(halve par).2.1,cost,fee]⟩
    obtain ⟨step,fee,hs⟩ := triple e
    rw [step,fee,pow_succ',Nat.mul_assoc] at go
    let v := (collatzStep^[j]) p-3^oddMoves p j*u
    have prior : (collatzStep^[j]) p=v+3^oddMoves p j*u := by unfold v;omega
    have par : v%2≠0 := by
      have := dvd_mul_of_dvd_right even (3^oddMoves p j)
      omega
    obtain ⟨x,base,hit,cost⟩ := ih even (by omega : 0<v) prior
    have odd : (collatzStep^[j]) x%2≠0 := hit ▸ par
    exact ⟨x,by rw [hs];exact base,by rw [(triple odd).1,hit];omega,
      by rw [(triple odd).2.1,cost,fee]⟩

end CollatzMarks.VisitRay
