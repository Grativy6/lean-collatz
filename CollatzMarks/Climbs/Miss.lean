import CollatzMarks.Climbs.Pairs

/-! The missed reading from BridgeClient defeats every smaller
2^s u − 1 through the old deadline at zero extra odd moves.
Only one start falls below the separation threshold. -/
namespace CollatzMarks.Climbs
open Reverse Entrance
open private weighted_ceiling from CollatzMarks.ReverseDepth
variable {k u n s q : ℕ}

private theorem tiny (small : s<6) : ¬AtCost (start 13 s) 74 6 := by
  have table : ∀ a∈List.range 6, ∀ j∈List.range 29,
      (collatzStep^[j]) (start 13 a) ≠ 74 ∨ 6<oddMoves (start 13 a) j :=
    by decide +kernel
  rintro ⟨j,hit,limit⟩
  have cut : j<29 := by
    have bound := weighted_ceiling (start 13 s) j
    rw [hit] at bound
    have price := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3*oddMoves (start 13 s) j≤18)
    have size : start 13 s≤415 := by
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : s≤5)
      unfold start;omega
    have max := bound.trans (Nat.mul_le_mul price size)
    by_contra! high
    have := Nat.pow_le_pow_right (by decide : 0<2) high
    omega
  exact (table _ (List.mem_range.mpr small) _ (List.mem_range.mpr cut)).elim
    (fun no => no hit) (fun late => limit.not_gt late)

private theorem tall (g : Site n k u 7 q) (large : k≠2 ∨ u≠13) :
    4*4^7<3^(2*k+2)*u := by
  have hi := g.hi
  have phase := g.phase.2.1
  by_cases high : 4≤k
  · have lo := g.phase.2.2
    exact lt_of_lt_of_le (by decide : 4*4^7<3^10*5)
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by omega))
  by_cases eq : k=2
  · subst k;norm_num at phase ⊢;omega
  have : k=3 := by omega
  subst k;norm_num at phase ⊢;omega

private theorem separated (g : Site n k u 7 q) : ¬Early u q := by
  have excl : ¬u∣123 ∧ ¬u∣251 := by
    have rem := g.phase.2.2
    by_cases short : u<252
    · exact (by decide +kernel : ∀ i∈List.range 252,
        i%8=5 → ¬i∣123 ∧ ¬i∣251) _ (List.mem_range.mpr short) rem
    exact ⟨fun h => short (by have := Nat.le_of_dvd (by decide : 0<123) h;omega),
      fun h => short (by have := Nat.le_of_dvd (by decide : 0<251) h;omega)⟩
  have eq := g.line
  rintro (⟨_,a⟩|⟨_,a⟩)
  · have := dvd_mul_of_dvd_right a 128
    rw [show 128*(q+1)=3^(2*k+2)*u+123 by omega] at this
    exact excl.1 ((Nat.dvd_add_right (dvd_mul_left _ _)).mp this)
  have := dvd_mul_of_dvd_right a 128
  rw [show 128*(q+2)=3^(2*k+2)*u+251 by omega] at this
  exact excl.2 ((Nat.dvd_add_right (dvd_mul_left _ _)).mp this)

theorem missed (hi : 2≤k) (src : n+5=2^(3*k)*u) (phase : 3^(2*k-1)*u%128=95)
    (small : s<3*k) : ¬Seen (start u s) n 0 (5*k+9) := by
  let q := (3^(2*k+2)*u)/128
  have g : Site n k u 7 q := by
    refine ⟨hi,src,le_rfl,?_⟩
    unfold q
    rw [show 2*k+2=2*k-1+3 by omega,pow_add,Nat.mul_right_comm _ (3^3)]
    omega
  rw [at_last,show 5*k+9=5*k+7+2 by omega,g.clock.1,g.clock.2,add_zero]
  by_cases large : k≠2 ∨ u≠13
  · have eq := g.line
    have near : Near u (2*k+2) 7 q := ⟨by omega,by omega,tall g large⟩
    rintro ⟨j,hit,fee⟩
    rcases near.cut g.live.1 g.live.2 (s:=s) (t:=j) ⟨hit,fee⟩ with ⟨_,h⟩|⟨_,_,_,_,_,bad⟩
    · exact separated g h
    omega
  push Not at large
  obtain ⟨rfl,rfl⟩ := large
  exact tiny small

end CollatzMarks.Climbs
