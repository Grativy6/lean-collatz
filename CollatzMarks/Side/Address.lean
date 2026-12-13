import CollatzMarks.Side.Switch

/-! Every prescribed clock and spare-odd budget can be defeated
on the even half. These examples still have an explicit later drop.
The same schedule can be placed in the component of any positive
start by the existing progression theorem. -/
namespace CollatzMarks.Side
open Entrance Reverse
variable {r t k z p d : ℕ}

theorem smaller (s : selected r k t) : LocalFloor.Return (home t) :=
  ⟨low r t,(landing s).1,(landing s).2,20+2*r+width r,0,rfl⟩

theorem excluded (s : selected r k t) : ¬LeastFailingReturn (home t) := by
  obtain ⟨p,lt,rem,meet⟩ := smaller s
  exact fun h => h.no_smaller_meeting lt rem meet

theorem in_component (hz : 0<z) (r k B : ℕ) :
    ∃ t>B, selected r k t ∧ Meet (home t) z := by
  obtain ⟨seed,s⟩ := choose_both r k
  let a := r+(width r+2)
  let m := 2^a*3^k
  obtain ⟨q,hq,_,meet⟩ := Progression.meets_every_address hz (12+a) (7+k) (home seed) (B+1)
  have big : q≤m*q := Nat.le_mul_of_pos_left _ (by unfold m;positivity)
  have eq : home seed+2^(12+a)*3^(7+k)*q=home (seed+m*q) := by
    unfold home m;rw [pow_add,pow_add];ring
  rw [eq] at meet
  exact ⟨seed+m*q,by omega,every_lift s q,meet⟩

theorem unbounded (H K B : ℕ) :
    ∃ t>B, ReachesOne (home t) ∧
      (∀ p<home t, p%12=5 → ¬Seen p (home t) K H) ∧
      ∃ j>H, (collatzStep^[j]) (home t)<home t ∧ (collatzStep^[j]) (home t)%12=5 := by
  obtain ⟨t,big,s,meet⟩ := in_component (by decide : 0<1) H K B
  obtain ⟨blocked,lt,mark⟩ := delayed s
  refine ⟨t,big,meet.reachesOne_iff.mpr ⟨0,rfl⟩,?_,20+2*H+width H,by omega,lt,mark⟩
  rintro p hp rem ⟨i,le,b,reach,cost⟩
  exact blocked p hp rem ⟨i,by omega,b,reach,by omega⟩

theorem beats_both_clocks (H J B : ℕ) :
    ∃ t>B, ReachesOne (home t) ∧ LocalFloor.Return (home t) ∧
      ∀ p<home t, p%12=5 → ∀ i≤H, ∀ j≤J,
        (collatzStep^[i]) (home t) ≠ (collatzStep^[j]) p := by
  obtain ⟨t,big,done,none,j,_,lt,rem⟩ := unbounded H J B
  refine ⟨t,big,done,⟨_,lt,rem,j,0,rfl⟩,?_⟩
  intro p low tag i hi u hu eq
  have paid : oddMoves p u≤u := by
    clear * - p u
    induction u with
    | zero => rfl
    | succ u ih => rw [oddMoves,oddUpdate];split <;> omega
  exact none p low tag ⟨i,hi,u,eq.symm,by omega⟩

theorem equivalent (r k B : ℕ) :
    CollatzTarget ↔ ∀ t>B, selected r k t → ReachesOne (low r t) := by
  constructor
  · intro all t _ s
    exact all _ (by have := (landing s).2;omega)
  intro rule n positive
  obtain ⟨t,big,s,meet⟩ := in_component positive r k B
  exact meet.reachesOne_iff.mp ((reachesOne_iterate_iff _ _).mp (rule t big s))

end CollatzMarks.Side
