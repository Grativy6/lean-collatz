import CollatzMarks.ReverseMinimum

/-! A shifted return with its ordinary duration, exact odd count,
and size estimate. The target may be even. -/
namespace CollatzMarks.LongReturn
open Reverse

structure Route (x y k a : ℕ) : Prop where
  positive : 0<y
  size : 3^k*(y+1) ≤ 2^a*(x+1)
  run : ∀ t, (collatzStep^[k+a]) (y+2^a*t)=x+3^k*t ∧
    oddMoves (y+2^a*t) (k+a)=k

theorem Route.nil {x : ℕ} (pos : 0<x) : Route x x 0 0 := by
  exact ⟨pos,le_rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem Route.direct {x y k a : ℕ} (w : Route x y k a) :
    (collatzStep^[k+a]) y=x ∧ oddMoves y (k+a)=k := by
  simpa using w.run 0

theorem cut {p x a : ℕ} (pos : 1≤a) (bal : 3*p+1=2^a*x) :
    (collatzStep^[1+a]) p=x ∧ oddMoves p (1+a)=1 := by
  have dv : 2∣3*p+1 := bal.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have odd : p%2≠0 := by omega
  have step : (collatzStep^[1]) p=2^a*x := by
    rw [Function.iterate_one,collatzStep,if_neg (mt Nat.even_iff.mp odd),bal]
  constructor
  · rw [Nat.add_comm,Function.iterate_add_apply,step,halve_pow]
  rw [oddMoves_add,step,oddMoves_halves]
  simp [oddMoves,oddUpdate,odd]

theorem Route.one {x y a : ℕ} (pos : 1≤a) (eq : 3*y+1=2^a*x) :
    Route x y 1 a := by
  have two : 2≤2^a := Nat.pow_le_pow_right (by decide : 0<2) pos
  have xp : 0<x := by by_contra! h;rw [show x=0 by omega,mul_zero] at eq;omega
  have lo := Nat.le_mul_of_pos_right (2^a) xp
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.mul_add (2^a),mul_one,pow_one];omega
  intro t
  apply cut pos
  calc
    _ = 3*y+1+3*(2^a*t) := by ring
    _ = _ := by rw [eq];ring

theorem Route.append {x y z i j a b : ℕ} (front : Route x y i a)
    (back : Route y z j b) : Route x z (i+j) (a+b) := by
  refine ⟨back.positive,?_,?_⟩
  · calc
      _ = 3^i*(3^j*(z+1)) := by rw [pow_add,Nat.mul_assoc]
      _ ≤ 3^i*(2^b*(y+1)) := Nat.mul_le_mul_left _ back.size
      _ = 2^b*(3^i*(y+1)) := by ring
      _ ≤ 2^b*(2^a*(x+1)) := Nat.mul_le_mul_left _ front.size
      _ = _ := by rw [pow_add];ring
  intro t
  obtain ⟨hit,cnt⟩ := back.run (2^a*t)
  rw [show 3^j*(2^a*t)=2^a*(3^j*t) by ring] at hit
  obtain ⟨goal,price⟩ := front.run (3^j*t)
  rw [show 2^(a+b)*t=2^b*(2^a*t) by rw [pow_add];ring,
      show 3^(i+j)*t=3^i*(3^j*t) by rw [pow_add];ring]
  constructor
  · rw [show i+j+(a+b)=i+a+(j+b) by omega,Function.iterate_add_apply,hit,goal]
  rw [show i+j+(a+b)=j+b+(i+a) by omega,oddMoves_add,cnt,hit,price,Nat.add_comm]

end CollatzMarks.LongReturn
