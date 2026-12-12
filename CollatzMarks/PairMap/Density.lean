import CollatzMarks.PairMap.Local

/-! Exact classification of pairs of affine forms which can meet on
a whole progression. Which progression we obtain depends on the pair. -/
namespace CollatzMarks.PairMap
open Reverse

/-- The ratio of positive slopes has no prime factors outside 2 and 3. -/
def Compatible (A B : ℕ) : Prop :=
  ∃ a b c d : ℕ, 2^a*3^b*A=2^c*3^d*B

variable {A B x y i j m : ℕ}

theorem Balanced.compatible (ok : Balanced A B x y) : Compatible A B := by
  obtain ⟨i,j,h,_,_,_,eq⟩ := ok
  refine ⟨h+1-i+oddMoves x i,oddMoves x i,h+1-j+oddMoves y j,oddMoves y j,?_⟩
  unfold rate at eq
  rw [show 6=(2:ℕ)*3 by decide,mul_pow,mul_pow,←Nat.mul_assoc,
      ←Nat.mul_assoc (2^(_-j)),←pow_add,←pow_add] at eq
  exact eq

/-- Even a progression with an arbitrary positive step forces equal rates. -/
theorem of_progression (pos : 0<m)
    (all : ∀ t, (collatzStep^[i]) (x+A*(m*t))=(collatzStep^[j]) (y+B*(m*t))) :
    Balanced A B x y := by
  have meet : (collatzStep^[i]) x=(collatzStep^[j]) y := by simpa using all 0
  have hit := all (2^(max i j+1))
  rw [Nat.mul_comm m,translate (le_max_left i j),translate (le_max_right i j),meet] at hit
  exact ⟨i,j,_,le_max_left i j,le_max_right i j,meet,
    Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel hit)⟩

theorem Strip.at_start (ok : Strip A B x y) :
    ∃ q, Balanced A B (A*q+x) (B*q+y) := by
  obtain ⟨q,h,i,j,all⟩ := ok
  refine ⟨q,of_progression (i:=i) (j:=j) (Nat.two_pow_pos h) ?_⟩
  intro t
  simpa only [Nat.mul_add, Nat.add_right_comm _ x, Nat.add_right_comm _ y] using all t

theorem Compatible.scale (ok : Compatible A B) (m : ℕ) : Compatible (A*m) (B*m) := by
  obtain ⟨a,b,c,d,eq⟩ := ok
  exact ⟨a,b,c,d,by rw [←Nat.mul_assoc,←Nat.mul_assoc,eq]⟩

theorem Compatible.strip (ok : Compatible A B) (pos : 0<B) (x y : ℕ) : Strip A B x y := by
  obtain ⟨a,b,c,d,eq⟩ := ok
  obtain ⟨e,m,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  let u := 2^a*3^b
  have left : A*u=2^(c+e)*3^d*m := by
    rw [Nat.mul_comm,show u*A=2^c*3^d*B from eq,fac,pow_add];ring
  have right : B*u=2^(a+e)*3^b*m := by
    unfold u
    rw [fac,pow_add];ring
  have small : Strip (A*u) (B*u) x y := by
    rw [left,right]
    exact smooth (Nat.odd_iff.mp odd) _ _ _ _ _ _
  obtain ⟨q,h,i,j,all⟩ := small
  have same : Balanced A B (A*(u*q)+x) (B*(u*q)+y) := by
    refine of_progression (i:=i) (j:=j) (show 0<u*2^h by unfold u;positivity) ?_
    intro t
    convert all t using 2 <;> ring
  obtain ⟨l,s,t,go⟩ := same.fixed
  exact ⟨u*q,l,s,t,fun z => by convert go z using 2 <;> ring⟩

theorem strip_iff (pos : 0<B) (A x y : ℕ) : Strip A B x y ↔ Compatible A B := by
  refine ⟨fun ok => ?_,fun ok => ok.strip pos x y⟩
  obtain ⟨_,hit⟩ := ok.at_start
  exact hit.compatible

/-- A prescribed residue modulo *any* positive integer can be retained.
After that, only new binary digits need to be chosen. -/
theorem Compatible.inside (ok : Compatible A B) (pos : 0<B) (x y r : ℕ) (step : 0<m) :
    ∃ a h i j : ℕ, ∀ t : ℕ,
      (collatzStep^[i]) (A*(r+m*(a+2^h*t))+x) =
      (collatzStep^[j]) (B*(r+m*(a+2^h*t))+y) := by
  obtain ⟨a,h,i,j,hit⟩ := (ok.scale m).strip (Nat.mul_pos pos step) (A*r+x) (B*r+y)
  exact ⟨a,h,i,j,fun t => by convert hit t using 2 <;> ring⟩

end CollatzMarks.PairMap
