import CollatzMarks.Allowance.Cap

/-! Preserve the actual checkpoint and both ordinary clocks.
Extending an earlier equality consumes the same odd moves on each side. -/
namespace CollatzMarks.Allowance
open ClockGap First158 Reverse
open private even_stop enough preceding from CollatzMarks.First158.Bit
variable {p t d i j h k : ℕ}

theorem at_deadline (seg : segmentAt 158 79 t)
    (lt : p < Side.home t) (mark : p%12=5) (div : 3^(d+1) ∣ Side.input t)
    (hit : (collatzStep^[j]) p=(collatzStep^[415]) (Side.home t))
    (cost : oddMoves p j ≤ 166+d) : oddMoves p j ≤ 172 := by
  by_cases even : 2 ∣ (collatzStep^[415]) (Side.home t)
  · have wide := (even_stop seg).mpr even
    obtain ⟨go,bill⟩ := advance (value wide) hit
    exact bill.symm.trans_le (ordinary_cap (.inr rfl) wide.1 (fall_at wide).1
      lt mark div go (bill.trans_le cost))
  obtain ⟨b,go,bill⟩ := preceding (lt.trans_le (enough seg)) even hit
  have dst : Side.high 158 t=2^78*(2*((collatzStep^[415]) (Side.home t))) := by
    rw [←Nat.mul_assoc,←pow_succ]
    exact (fall_at seg).1
  exact bill.symm.trans_le (ordinary_cap (.inl rfl) seg.1 dst lt mark div go (bill.trans_le cost))

theorem six (bits : t%2^237 = index%2^237) (div : 3^(d+1) ∣ Side.input t)
    (lt : p < Side.home t) (mark : p%12=5) (le : i ≤ 415)
    (cost : oddMoves p j ≤ oddMoves (Side.home t) i+d)
    (hit : (collatzStep^[j]) p=(collatzStep^[i]) (Side.home t)) :
    oddMoves p j ≤ oddMoves (Side.home t) i+6 := by
  have seg := (short_class _).mpr bits
  have price : oddMoves (Side.home t) 415=166 := (fall_at seg).2
  obtain ⟨u,eq⟩ := Nat.exists_eq_add_of_le le
  have go : (collatzStep^[j+u]) p=(collatzStep^[415]) (Side.home t) := by
    rw [eq,Nat.add_comm j u,Nat.add_comm i u,Function.iterate_add_apply,
      Function.iterate_add_apply,hit]
  rw [eq,oddMoves_add] at price
  have bound : oddMoves p (j+u) ≤ 166+d := by
    rw [oddMoves_add,hit]
    clear * - price cost; omega
  have ans := at_deadline seg lt mark div go bound
  rw [oddMoves_add,hit] at ans
  clear * - price ans; omega

theorem complete (bits : t%2^237 = index%2^237) (div : 3^(d+1) ∣ Side.input t)
    (lt : p < Side.home t) (mark : p%12=5) (le : i ≤ 415)
    (cost : oddMoves p j ≤ oddMoves (Side.home t) i+d) :
    (collatzStep^[j]) p=(collatzStep^[i]) (Side.home t) ↔
      t%2^238=index ∧ p=visitor t ∧ i=415 ∧ j=430 := by
  constructor
  · intro hit
    exact (First158.complete bits lt mark le (six bits div lt mark le cost hit)).mp hit
  rintro ⟨row,rfl,rfl,rfl⟩
  exact (First158.record row).2.2.1

theorem verdict (bits : t%2^237 = index%2^237) (div : 3^(d+1) ∣ Side.input t)
    (le : h ≤ 415) :
    Side.By t d h ↔ t%2^238=index ∧ h=415 ∧ 6 ≤ d := by
  constructor
  · rintro ⟨p,lt,mark,i,bound,j,hit,cost⟩
    obtain ⟨row,_,time,_⟩ := (complete bits div lt mark (bound.trans le) cost).mp hit
    exact ⟨row, le.antisymm (time ▸ bound), (charge row d).mp
      ⟨p,lt,mark,i,bound.trans le,j,hit,cost⟩⟩
  rintro ⟨row,rfl,price⟩
  exact (charge row d).mpr price

theorem at_any_price (row : t%2^238=index) (div : 3^(d+1) ∣ Side.input t) (fee : 6 ≤ d)
    (h : ℕ) : Side.By t d h ↔ 415 ≤ h := by
  have bits := (short_class _).mp (previous ((full_class _).mpr row))
  rcases le_total h 415 with le|le
  · rw [verdict bits div le]
    exact ⟨fun x => x.2.1.ge, fun e => ⟨row,le.antisymm e,fee⟩⟩
  exact iff_of_true (ClockGap.by_later le ((charge row d).mpr fee)) le

theorem selected (pick : Side.selected 158 k t) (h : ℕ) :
    Side.By t (6+k) h ↔ 415 ≤ h :=
  at_any_price ((full_class _).mp (restrict pick (by decide : 80 ≤ Side.width 158)))
    (Side.cost_free pick) (Nat.le_add_right ..) h

end CollatzMarks.Allowance
