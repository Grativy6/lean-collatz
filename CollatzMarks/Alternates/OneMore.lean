import CollatzMarks.Alternates.Resolution

/-! A 74-odd path forces a 73-odd unit path on the same input.
No conclusion is drawn here about ordinary costs above that budget. -/
namespace CollatzMarks.Alternates
open Reverse
open private plain_price from CollatzMarks.Alternates.Lookup

private theorem mate {p : ℕ} (half : 2∣p+1) :
    ∃ u, 2*(u+1)=3*(p+1) ∧ u%3=2 := by
  refine ⟨3*((p+1)/2)-1,by omega,by omega⟩

/-- A partner that uses exactly 74 odd moves would already supply
a cheaper return prime to three. The first ordinary clock remains 51. -/
theorem one_more {q p j : ℕ} (hit : reaches q p j) (count : oddMoves p j=74) :
    j=177 ∧ fits false q ∧ quoteFor false q%3=2 ∧
      2*(quoteFor false q+1)=3*(p+1) := by
  obtain ⟨_,b,time,visit,ct⟩ := invoice hit
  obtain ⟨duration,x,endAt,price,eq⟩ :=
    split_route (k:=42) hit.1 visit (by omega) (.inr rfl)
  obtain ⟨i,rfl⟩ := possibilities endAt price
  have finalTime : j=177 := by rw [time,duration]
  have even : 2∣3^42*(p+1) := by
    rw [←eq];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have half := ((by decide : Nat.Coprime 2 3).pow_right 42).dvd_of_dvd_mul_left even
  obtain ⟨u,rel,digit⟩ := mate half
  have yes : 2^41*(pivot i q+1)=3^41*(u+1) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [←Nat.mul_assoc,←pow_succ',eq,Nat.mul_left_comm 2,rel,pow_succ 3,Nat.mul_assoc]
  obtain ⟨low,sel⟩ := plain_match yes
  have got : quoteFor false q=u := by
    rw [quoteFor,sel];exact (plain_price yes low).symm
  have ok : fits false q := by rw [fits,sel];exact low
  rw [got]
  exact ⟨finalTime,ok,digit,rel⟩

/-- Allowing a 74th odd move gives no new unit cases on this progression. -/
theorem within74 (q : ℕ) :
    (∃ p j, reaches q p j ∧ p%3≠0 ∧ oddMoves p j≤74) ↔ saves q := by
  constructor
  · rintro ⟨p,j,hit,prime,cap⟩
    by_cases short : oddMoves p j≤73
    · exact (save_iff q).mpr ⟨p,j,⟨hit,short⟩,prime⟩
    obtain ⟨_,yes,mod,_⟩ := one_more hit (by omega)
    exact ⟨yes,(right_trit q).mp (by omega)⟩
  intro h
  obtain ⟨p,j,⟨hit,b⟩,prime⟩ := (save_iff q).mp h
  exact ⟨p,j,hit,prime,by omega⟩

theorem nonunit_control :
    ¬∃ p j, reaches (code .one) p j ∧ p%3≠0 ∧ oddMoves p j≤74 := by
  rw [within74];decide +kernel

end CollatzMarks.Alternates
