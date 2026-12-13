import CollatzMarks.Neighbor.Phase
import CollatzMarks.VisitRay.Family

/-! The two affine visitors to a checkpoint with first mark five.
Both winning paths pay exactly the same number of odd moves as
the target, regardless of the length of the climb. -/
namespace CollatzMarks.Neighbor.Clocks
open Reverse
variable {q r u : ℕ}

def original (q : ℕ) := 53+192*q
def pivot (q : ℕ) := 5+18*q
def first (q : ℕ) := 5+24*q
def second (q : ℕ) := 29+96*q

private theorem head {n y k : ℕ} (odd : n%2=1) (eq : 3*n+1=2^k*y) :
    (collatzStep^[1+k]) n=y ∧ oddMoves n (1+k)=1 := by
  have step : (collatzStep^[1]) n=2^k*y := by
    rw [Function.iterate_one,collatzStep,if_neg (by rw [Nat.even_iff];omega),eq]
  constructor
  · rw [Nat.add_comm,Function.iterate_add_apply,step,halve_pow]
  rw [oddMoves_add,step,oddMoves_halves]
  simp [oddMoves,oddUpdate,odd]

theorem start (q : ℕ) :
    (collatzStep^[6]) (original q)=pivot q ∧ oddMoves (original q) 6=1 :=
  head (k:=5) (by unfold original;omega) (by unfold original pivot;ring)

theorem low (q : ℕ) :
    (collatzStep^[4]) (first q)=pivot q/2 ∧ oddMoves (first q) 4=1 :=
  head (k:=3) (by unfold first;omega) (by unfold first pivot;norm_num;omega)

theorem high (q : ℕ) :
    (collatzStep^[4]) (second q)=2*pivot q+1 ∧ oddMoves (second q) 4=1 :=
  head (k:=3) (by unfold second;omega) (by unfold second pivot;ring)

def Left (q r : ℕ) :=
  (collatzStep^[2*r+7]) (original q) = (collatzStep^[2*r+4]) (first q)

def Right (q r : ℕ) :=
  (collatzStep^[2*r+8]) (original q) = (collatzStep^[2*r+7]) (second q)

theorem left (run : pivot q+1=2^r*u) (odd : u%2=1) :
    (Left q r ↔ 3^r*u%4=1) ∧
    (Left q r → oddMoves (original q) (2*r+7) = oddMoves (first q) (2*r+4)) := by
  have pos : 0<r := by
    by_contra! no
    rw [show r=0 by omega,pow_zero,one_mul] at run
    unfold pivot at run;omega
  obtain ⟨check,bill⟩ := short_phase run pos odd
  have eq : Left q r ↔ shortHit (pivot q) r := by
    rw [Left,show 2*r+7=2*r+1+6 by omega,Function.iterate_add_apply,
      Function.iterate_add_apply collatzStep (2*r) 4,(start q).1,(low q).1]
    rfl
  refine ⟨eq.trans check,?_⟩
  intro hit
  rw [show 2*r+7=6+(2*r+1) by omega,show 2*r+4=4+2*r by omega,
    oddMoves_add,oddMoves_add (first q) 4 (2*r),(start q).1,(low q).1,(start q).2,(low q).2,bill (eq.mp hit)]

theorem right (run : pivot q+1=2^r*u) (odd : u%2=1) :
    (Right q r ↔ 3^r*u%4=3) ∧
    (Right q r → oddMoves (original q) (2*r+8) = oddMoves (second q) (2*r+7)) := by
  obtain ⟨check,bill⟩ := long_phase run odd
  have eq : Right q r ↔ longHit (pivot q) r := by
    rw [Right,show 2*r+8=2*r+2+6 by omega,show 2*r+7=2*r+3+4 by omega,
      Function.iterate_add_apply,Function.iterate_add_apply collatzStep (2*r+3) 4,
      (start q).1,(high q).1]
    rfl
  refine ⟨eq.trans check,?_⟩
  intro hit
  rw [show 2*r+8=6+(2*r+2) by omega,show 2*r+7=4+(2*r+3) by omega,
    oddMoves_add,oddMoves_add (second q) 4 (2*r+3),(start q).1,(high q).1,(start q).2,(high q).2,bill (eq.mp hit)]

theorem zero (run : pivot q+1=2^r*u) (odd : u%2=1) :
    VisitRay.By (original q) 0 (2*r+8) := by
  have phase := odd_exit odd r
  rcases (show 3^r*u%4=1 ∨ 3^r*u%4=3 by omega) with a|a
  · obtain ⟨h,w⟩ := left run odd
    have hit := h.mpr a
    exact ⟨first q,by unfold first original;omega,by unfold first;omega,2*r+7,by omega,2*r+4,
      (show (collatzStep^[2*r+4]) (first q)=(collatzStep^[2*r+7]) (original q) from
        Eq.symm hit), (w hit).symm.le⟩
  obtain ⟨h,w⟩ := right run odd
  have hit := h.mpr a
  exact ⟨second q,by unfold second original;omega,by unfold second;omega,_,le_rfl,_,Eq.symm hit,
    (w hit).symm.le⟩

end CollatzMarks.Neighbor.Clocks
