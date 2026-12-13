import CollatzMarks.FiveExit.Example

/-! After the lower exit, track both the ordinary clock and the
number of odd updates. A guarded endpoint also protects all
earlier observations, including an unpaired odd step. -/
namespace CollatzMarks.FiveExit.Fork
open Beyond Entrance Reverse
variable {k n m z a j d : ℕ}

abbrev Track (n k m : ℕ) := Chain n (pairs k) (2048*m+453)

structure Point (n k j z a : ℕ) : Prop where
  atStep : (collatzStep^[12*k+j]) n=z
  paid : oddMoves n (12*k+j)=5*k+a

theorem start (c : Track n k m) : Point n k 13 (9*m+2) 2 := by
  obtain ⟨go,fee⟩ := near c (by omega) (by decide : 5≤5)
  rw [show 2^(5-5)=1 by decide,one_mul,
    show last (2048*m+453)=2*(9*m+2) by unfold last;omega] at go
  constructor
  · rw [show 12*k+13=12*k+7+5+1 by omega,Function.iterate_succ_apply',go]
    simp [collatzStep]
  rw [show 12*k+13=12*k+7+5+1 by omega,oddMoves,go,fee]
  simp [oddUpdate,A]

theorem Point.half (p : Point n k j z a) (even : z%2=0) : Point n k (j+1) (z/2) a := by
  constructor
  · rw [←Nat.add_assoc,Function.iterate_succ_apply',p.atStep,collatzStep,
      if_pos (Nat.even_iff.mpr even)]
  rw [←Nat.add_assoc,oddMoves,p.paid,p.atStep,oddUpdate,if_pos even,add_zero]

theorem Point.odd (p : Point n k j z a) (odd : z%2=1) : Point n k (j+1) (3*z+1) (a+1) := by
  constructor
  · rw [←Nat.add_assoc,Function.iterate_succ_apply',p.atStep,collatzStep,
      if_neg (by rw [Nat.even_iff];omega)]
  rw [←Nat.add_assoc,oddMoves,p.paid,p.atStep,oddUpdate,if_neg (by omega),Nat.add_assoc]

theorem Point.pair (p : Point n k j z a) (odd : z%2=1) :
    Point n k (j+2) ((3*z+1)/2) (a+1) :=
  (p.odd odd).half (by omega)

theorem Point.guard (p : Point n k j z a) (c : Track n k m)
    (band : Band n n d 8 12) (width offset credit margin base : ℕ)
    (enough : base≤k)
    (line : 2*(115*2^width*z)=3^a*code (2048*m+453)+2*offset)
    (endpt : z%2=1 ∨ z%3=2)
    (cert : Certified ⟨width,a,offset,credit,margin,base⟩) :
    Clear n d (12*k+j) := by
  have view : Scene n k (2048*m+453) z ⟨width,a,offset,credit,margin,base⟩ :=
    ⟨c,enough,by omega,line,endpt,cert⟩
  rw [clear_iff,p.atStep,p.paid]
  apply view.denied
  apply band.narrow
  have := Cut.cap ⟨width,a,offset,credit,margin,base⟩
  omega

theorem start_lt {b : ℕ} (c : Track n k m) (hi : 10≤k)
    (rate : 2050*3^(5*k+2)≤2048*2^(7*k+11)*b) : 9*m+2<b*n := by
  have g : Scene n k (2048*m+453) (9*m+2) ⟨10,2,71,156,4,10⟩ :=
    ⟨c,hi,by omega,by norm_num [code];omega,.inr (by omega),by decide +kernel⟩
  have low : 8*4*2^10<n := g.big.1
  have le : 2^(7*k+11)*(9*m+2)<3^(5*k+2)*(n+2) := by
    rw [show 7*k+11=H k 10 by unfold H;omega]
    have a : 2^(H k 10)*(3*(9*m+2))<3^(5*k+2)*(3*(n+2)+0) := g.upper
    rw [add_zero,Nat.mul_left_comm _ 3,Nat.mul_left_comm (3^_) 3] at a
    exact Nat.lt_of_mul_lt_mul_left a
  apply Nat.lt_of_mul_lt_mul_left (a:=2048*2^(7*k+11))
  calc
    _ = 2048*(2^(7*k+11)*(9*m+2)) := Nat.mul_assoc ..
    _ < 2048*(3^(5*k+2)*(n+2)) := Nat.mul_lt_mul_of_pos_left le (by decide)
    _ = 3^(5*k+2)*(2048*(n+2)) := Nat.mul_left_comm ..
    _ ≤ 3^(5*k+2)*(2050*n) := Nat.mul_le_mul_left _ (by omega)
    _ = 2050*3^(5*k+2)*n := by ring
    _ ≤ _ := by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ rate

end CollatzMarks.FiveExit.Fork
