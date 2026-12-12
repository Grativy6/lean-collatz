import CollatzMarks.Mirror.At53.Census

/-! Ordinary contacts with a smaller positive unit. At some budgets
any new-looking route already contains a cheaper one. -/
namespace CollatzMarks.ExitBudget
open Reverse Mirror
open private inherited from CollatzMarks.Mirror.FourRoots

/-- At most k odd operations to a specified observation, from any
smaller start prime to three. There is no first-visit requirement. -/
def Reach (n y k : ℕ) : Prop :=
  ∃ p t, p<n ∧ p%3≠0 ∧ (collatzStep^[t]) p=y ∧ oddMoves p t≤k

/-- The original and the partner advance together after a contact. -/
def Touch (n i b : ℕ) := Reach n ((collatzStep^[i]) n) (oddMoves n i + b)

variable {n y k i j b c : ℕ}

theorem Reach.mono (h : Reach n y b) (le : b≤c) : Reach n y c := by
  obtain ⟨p,t,small,unit,hit,bill⟩ := h
  exact ⟨p,t,small,unit,hit,bill.trans le⟩

theorem Touch.advance (h : Touch n i b) (le : i≤j) : Touch n j b := by
  obtain ⟨p,t,small,unit,hit,bill⟩ := h
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨p,t+a,small,unit,?_,?_⟩
  · rw [Nat.add_comm t,Nat.add_comm i,Function.iterate_add_apply,Function.iterate_add_apply,hit]
  rw [oddMoves_add,oddMoves_add n,hit];omega

theorem Touch.removes (h : Touch n i b) : ¬LeastUnitFailure n := by
  obtain ⟨p,t,small,unit,hit,_⟩ := h
  exact fun bad => bad.no_meeting small unit ⟨_,_,hit.symm⟩

/-- A new route at budget k+1 must fit in a short interval of clocks.
After dropping its first odd update and at least one halving, the next
odd state must be at least n or it would be a cheaper witness. -/
theorem first_interval {p t : ℕ} (positive : 0<k) (miss : ¬Reach n y k)
    (small : p<n) (unit : p%3≠0) (hit : (collatzStep^[t]) p=y)
    (cost : oddMoves p t=k+1) :
    6^k*n ≤ 2^(t-2)*y ∧ 2^t*(y-2*2^(k+1))<6^(k+1)*n := by
  obtain ⟨u,v,sum,odd,tail⟩ := odd_suffix positive (by omega : k≤oddMoves p t)
  have parts := cost
  rw [sum,oddMoves_add,tail] at parts
  have dur := Alternates.spacing_end odd (by omega : oddMoves p u=1)
  have go : (collatzStep^[v]) ((collatzStep^[u]) p)=y := by
    rw [←Function.iterate_add_apply,Nat.add_comm,←sum,hit]
  have floor : n≤(collatzStep^[u]) p := by
    by_contra! cheaper
    exact miss ⟨_,_,cheaper,inherited unit u,go,tail.le⟩
  have base := At53.base_lower v ((collatzStep^[u]) p)
  rw [tail,go] at base
  refine ⟨?_,(Alternates.bill hit cost).trans_lt (Nat.mul_lt_mul_of_pos_left small (by positivity))⟩
  exact (Nat.mul_le_mul_left _ floor).trans
    (base.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))))

/-- Above the stated height, the two bounds cannot accommodate two
distinct ordinary times at the first successful odd budget. -/
theorem unique_time {p q t v : ℕ} (positive : 0<k) (miss : ¬Reach n y k)
    (tall : 8*2^(k+1)≤y)
    (small : p<n) (unit : p%3≠0) (hit : (collatzStep^[t]) p=y) (cost : oddMoves p t=k+1)
    (small' : q<n) (unit' : q%3≠0) (hit' : (collatzStep^[v]) q=y) (cost' : oddMoves q v=k+1) :
    t=v := by
  have two {w a : ℕ} (h : oddMoves w a=k+1) : 2≤a := by
    have := moves_le w a;omega
  have ordered {i j : ℕ} (lo : 6^k*n≤2^(i-2)*y)
      (hi : 2^j*(y-2*2^(k+1))<6^(k+1)*n) (len : 2 ≤ i) : j≤ i := by
    by_contra! lt
    apply hi.not_ge
    calc
      _ = 6*(6^k*n) := by rw [pow_succ',Nat.mul_assoc]
      _ ≤ 6*(2^(i-2)*y) := Nat.mul_le_mul_left _ lo
      _ = 2^(i-2)*(6*y) := by ring
      _ ≤ 2^(i-2)*(8*(y-2*2^(k+1))) := Nat.mul_le_mul_left _ (by omega)
      _ = 2^(i+1)*(y-2*2^(k+1)) := by
        rw [←Nat.mul_assoc,show i+1=i-2+3 by omega,pow_add 2 (i-2) 3];rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt)
  obtain ⟨a,b⟩ := first_interval positive miss small unit hit cost
  obtain ⟨c,d⟩ := first_interval positive miss small' unit' hit' cost'
  exact le_antisymm (ordered c b (two cost')) (ordered a d (two cost))

/-- Two integer comparisons can show that one additional odd move
buys no new contacts, with no restriction on the partner's clock. -/
theorem plateau {cut : ℕ} (positive : 0<k)
    (low : 2^cut*y<6^k*n)
    (high : 6^(k+1)*n≤2^(cut+3)*(y-2*2^(k+1))) :
    Reach n y (k+1) ↔ Reach n y k := by
  refine ⟨?_,fun ok => ok.mono (by omega)⟩
  rintro ⟨p,t,small,unit,hit,bill⟩
  by_contra miss
  have cost : oddMoves p t=k+1 := by
    by_contra ne;exact miss ⟨p,t,small,unit,hit,by omega⟩
  obtain ⟨bot,top⟩ := first_interval positive miss small unit hit cost
  by_cases short : t≤cut+2
  · exact low.not_ge (bot.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega))))
  exact top.not_ge (high.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (by omega))))

end CollatzMarks.ExitBudget
