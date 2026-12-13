import CollatzMarks.Spare.Twin

/-! At the minimum price all eight shapes round to one and the
same positive start. We retain the incoming clock as well. -/
namespace CollatzMarks.Spare
open Reverse Entrance Halving
variable {n r s i b c d a w L p t j : ℕ}

def source (n : ℕ) := 16384*(n+1)/19683-1

theorem Listed.widths (z : Listed r i b c a w) :
    2^b≤a ∧ w%2=1 ∧
    ((b+c=4 ∧ 2^(b+c)=16 ∧ (w=5 ∨ w=7)) ∨
     (b+c=5 ∧ 2^(b+c)=32 ∧ 5≤w ∧ w≤13)) := by
  rcases z with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> decide

private theorem residue (tag : n%19683∈tags) (small : w=5 ∨ w=7) :
    ¬2187∣16*(n+1)-w+1 := by
  simp [tags] at tag
  omega

private theorem quotient (eq : 16384*(n+1)=19683*(p+1)+a) (lt : a<19683) :
    p=source n := by unfold source;omega

theorem prefix_price (tag : n%19683∈tags) (z : Listed r i b c a w)
    (high : 31≤n) (lt : p<n)
    (hit : (collatzStep^[j]) p=gate n b c a w) (price : oddMoves p j≤9) :
    p=source n ∧ j+(b+c)=23 ∧ oddMoves p j=9 := by
  obtain ⟨neg,par,kind⟩ := z.widths
  rw [gate,if_neg neg.not_gt] at hit
  rcases kind with ⟨size,scale,tiny⟩|⟨size,scale,lo,hi⟩
  · rw [scale] at hit
    obtain ⟨t,len,go,fee,mode⟩ := access lt high (.inl rfl)
      (by omega : 16*n≤16*(n+1)-w) (by omega) hit (by omega)
    have side : t=oddMoves p j ∨ t=oddMoves p j+1 := by unfold Form at mode;omega
    obtain ⟨k,le,eq⟩ := Second.address fee side
    rw [go] at eq
    have low : 7≤oddMoves p j := by unfold Form at mode;omega
    have nonzero : ¬2187∣2^t*(16*(n+1)-w+1) := fun div =>
      residue tag tiny (((by decide : Nat.Coprime 2187 2).pow_right t).dvd_of_dvd_mul_left div)
    have good : 2^t*(16*(n+1)-w+1) ≡ Second.offset (oddMoves p j) t k [MOD 2187] := by
      rw [eq]
      exact Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left
        (pow_dvd_pow 3 low) _)
    have skip : ¬2187∣Second.offset (oddMoves p j) t k := fun div =>
      nonzero (Nat.modEq_zero_iff_dvd.mp (good.trans (Nat.modEq_zero_iff_dvd.mpr div)))
    have diff : t≠oddMoves p j := by
      intro h;rw [Second.offset,if_pos h] at skip;exact skip (dvd_zero _)
    have paid : oddMoves p j=9 := by unfold Form at mode;omega
    have ticks : t=10 := by omega
    rw [paid,ticks] at eq skip
    rw [paid] at le
    have bound : Second.offset 9 10 k≤13122 := by
      clear * - skip le
      interval_cases k <;> first | decide | exact (skip (by decide)).elim
    refine ⟨quotient (a:=Second.offset 9 10 k+1024*(w-1)) (by omega) (by omega),by omega,paid⟩
  rw [scale] at hit
  obtain ⟨t,len,go,fee,mode⟩ := access lt high (.inr rfl)
    (by omega : 32*n≤32*(n+1)-w) (by omega) hit (by omega)
  have paid : oddMoves p j=9 := by unfold Form at mode;omega
  have ticks : t=9 := by unfold Form at mode;omega
  rw [paid,←ticks] at fee
  have exactPrice := Second.all_odd fee
  rw [go,ticks] at exactPrice
  exact ⟨quotient (a:=512*(w-1)) (by omega) (by omega),by omega,paid⟩

end CollatzMarks.Spare
