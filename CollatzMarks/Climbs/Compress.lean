import CollatzMarks.Climbs.Clock

/-! Read an even endpoint obtained by an odd update. Halve both
ends. At an output congruent to two modulo three, the last halving
is forced. This gives equivalence in both directions. -/
namespace CollatzMarks.Climbs
open Thin Incoming Reverse
open private profile_end from CollatzMarks.Window
variable {x y H b s u j : ℕ}

theorem halve_both (rem : y%3=2) :
    ((collatzStep^[j]) (2*x)=2*y ∧ oddMoves (2*x) j=b) ↔
    ((collatzStep^[j]) x=y ∧ oddMoves x j=b) := by
  have same : (collatzStep^[j+1]) (2*x)=(collatzStep^[j]) x := by
    rw [Function.iterate_succ_apply];simp [collatzStep]
  have paid : oddMoves (2*x) (j+1)=oddMoves x j := by
    rw [Nat.add_comm j,oddMoves_add];simp [oddMoves,oddUpdate,collatzStep]
  rw [Function.iterate_succ_apply'] at same
  rw [oddMoves] at paid
  constructor
  · rintro ⟨go,fee⟩
    rw [go] at same paid
    exact ⟨by rw [←same];simp [collatzStep],by simp [←paid,fee,oddUpdate]⟩
  rintro ⟨go,fee⟩
  rw [go,collatzStep] at same
  split at same
  · rename_i h
    rw [Nat.even_iff] at h
    rw [oddUpdate,if_pos h] at paid
    exact ⟨by omega,by omega⟩
  omega

theorem compress (rem : y%3=2) :
    ((collatzStep^[H+b]) x=y ∧ oddMoves x (H+b)=b) ↔
    shortcutProfile H x=(b,y) := by
  constructor
  · rintro ⟨go,paid⟩
    obtain ⟨t,clock,reach⟩ := AfterTurn.finish (by omega) go
    have cost := (profile_bill t x).1
    change t+odds t x=_ at clock
    rw [clock,paid] at cost
    rw [←cost] at clock
    have equal : t=H := by omega
    subst t
    exact Prod.ext cost.symm ((profile_end H x).trans reach)
  intro eq
  have fee : odds H x=b := congrArg Prod.fst eq
  have go : (shortcut^[H]) x=y := (profile_end H x).symm.trans (congrArg Prod.snd eq)
  obtain ⟨paid,hit⟩ := profile_bill H x
  rw [fee] at paid hit
  exact ⟨hit.trans go,paid⟩

theorem last_iff (odd : u%2=1) (shape : y%6=4) :
    Last u s y H b ↔ shortcutProfile H (3^s*u/2)=(b,y/2) := by
  have parity := Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow (n:=s)).mul (Nat.odd_iff.mpr odd))
  have iff := (halve_both (j:=H+b) (x:=3^s*u/2) (b:=b) (by omega : y/2%3=2)).trans
    (compress (by omega : y/2%3=2))
  rwa [show 2*(3^s*u/2)=3^s*u-1 by omega,show 2*(y/2)=y by omega] at iff

end CollatzMarks.Climbs
