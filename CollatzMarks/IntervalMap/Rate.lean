import CollatzMarks.IntervalMap.Weight

/-! A common ratio of input strides fixes both clock differences
across all pairs. Terminal offsets constrain that ratio. -/
namespace CollatzMarks.IntervalMap
open PairMap Reverse
open private unique_time from CollatzMarks.Roll.PairReturn

def RateEq (A B h i j a b : ℕ) :=
  2^(h+1-i)*6^a*A=2^(h+1-j)*6^b*B

def Edge (A B h x y : ℕ) := ∃ i≤h, ∃ j≤h,
  (collatzStep^[i]) x=(collatzStep^[j]) y ∧ RateEq A B h i j (oddMoves x i) (oddMoves y j)

def Cover (F : Finset ℕ) (A B h : ℕ) := ∀ y ∈ F, ∃ x ∈ F, Edge A B h x y

def Ratio (A B d : ℕ) := A*3^d=B*4^d

variable {A B h i j a b k l u v d x y : ℕ}

theorem Edge.meet (edge : Edge A B h x y) : Meet x y := by
  obtain ⟨i,_,j,_,hit,_⟩ := edge
  exact ⟨i,j,hit⟩

theorem RateEq.flip (eq : RateEq A B h i j a b) : RateEq B A h j i b a := Eq.symm eq

theorem RateEq.diff (eq : RateEq A B h i j a b) (other : RateEq A B h k l u v)
    (pos : 0<A) (li : i≤h) (lj : j≤h) (lk : k≤h) (ll : l≤h) :
    i+l=j+k ∧ a+v=b+u := by
  have cross : 6^(a+v)*2^(h+1-i+(h+1-l))=6^(b+u)*2^(h+1-j+(h+1-k)) := by
    apply Nat.eq_of_mul_eq_mul_right pos
    unfold RateEq at eq other
    simp only [pow_add]
    calc
      _ = (2^(h+1-i)*6^a*A)*(2^(h+1-l)*6^v) := by ring
      _ = (2^(h+1-j)*6^b)*(2^(h+1-l)*6^v*B) := by rw [eq];ring
      _ = _ := by rw [←other];ring
  have time := unique_time cross
  rw [time] at cross
  exact ⟨by omega,Nat.pow_right_injective (by decide : 1<6)
    (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) cross)⟩

theorem power_rate (le : i≤h) (time : i=j+3*d) (moves : a=b+d) :
    RateEq A B h i j a b ↔ Ratio A B d := by
  let p := 2^(h+1-i)*6^b*2^d
  have pos : 0<p := by unfold p;positivity
  have m : 6^d=2^d*3^d := by rw [←mul_pow];rfl
  have t : 2^(3*d)=2^d*4^d := by rw [pow_mul,←mul_pow];rfl
  have left : 2^(h+1-i)*6^a*A=p*(A*3^d) := by
    unfold p
    rw [moves,pow_add 6,m];ring
  have right : 2^(h+1-j)*6^b*B=p*(B*4^d) := by
    unfold p
    rw [show h+1-j=h+1-i+3*d by omega,pow_add 2,t];ring
  rw [RateEq,left,right,Ratio]
  exact ⟨Nat.eq_of_mul_eq_mul_left pos,congrArg (p*·)⟩

theorem RateEq.timing (eq : RateEq A B h i j a b) (pos : 0<A) (li : i≤h) (lj : j≤h)
    (scale : Ratio A B d) : i=j+3*d ∧ a=b+d := by
  have more : RateEq A B (h+3*d) i j a b := by
    unfold RateEq at eq ⊢
    rw [show h+3*d+1-i=3*d+(h+1-i) by omega,show h+3*d+1-j=3*d+(h+1-j) by omega,
      pow_add,pow_add]
    simpa only [Nat.mul_assoc] using congrArg (2^(3*d)*·) eq
  have ref : RateEq A B (h+3*d) (3*d) 0 d 0 :=
    (power_rate (by omega) (by omega) (by omega)).mpr scale
  obtain ⟨t,c⟩ := more.diff ref pos (by omega) (by omega) (by omega) (by omega)
  omega

theorem RateEq.ratio (eq : RateEq A B h i j a b) (li : i≤h) (lj : j≤h)
    (strict : B<A) (neutral : i+3*b=j+3*a) : ∃ d>0, Ratio A B d := by
  by_cases small : a≤b
  · have rev : Ratio B A (b-a) :=
      (power_rate lj (by omega) (by omega)).mp eq.flip
    have comp : B*3^(b-a)<A*4^(b-a) :=
      (Nat.mul_lt_mul_of_pos_right strict (by positivity : 0<3^(b-a))).trans_le
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3≤4) _))
    exact False.elim (comp.ne rev)
  exact ⟨a-b,by omega,(power_rate li (by omega) (by omega)).mp eq⟩

end CollatzMarks.IntervalMap
