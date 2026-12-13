import CollatzMarks.FiveExit.Height

/-! Three exact clocks. The original partner catches up after
eight extra steps throughout the family. Before the ninth block
another smaller start always gets there sooner. -/
namespace CollatzMarks.FiveExit
open Beyond Entrance Reverse
variable {n k x j d : ℕ}

private theorem at_first {y a : ℕ}
    (now : Clear n d j) (go : (collatzStep^[j+1]) n=y)
    (cost : oddMoves n (j+1)=a) (hit : Sender n y (a+d)) (i : ℕ) :
    Clear n d i ↔ i<j+1 := by
  have endpt : ¬Clear n d (j+1) := by rw [clear_iff,go,cost,not_not];exact hit
  constructor
  · intro h; by_contra! far; exact endpt (h.earlier far)
  intro lt;exact now.earlier (by omega)

private theorem detour {z m : ℕ} (eq : z=27*m+13) (lo : 2*z<3*n) :
    Sender n (4*z) 3 := by
  let p := 16*m+7
  let a := 24*m+11
  let b := 36*m+17
  have start := Halving.direct (by unfold p;omega : p<n) (by unfold p;omega : 0<p) (d:=0)
  obtain ⟨q,pos,small,reach⟩ := start
  have one : AtCost q (2*a) 1 := by
    rw [show 2*a=3*p+1 by unfold p a;omega]
    exact Halving.triple reach (by unfold p;omega)
  have two : AtCost q (2*b) 2 := by
    rw [show 2*b=3*a+1 by unfold a b;omega]
    exact Halving.triple (Halving.halve one) (by unfold a;omega)
  rw [show 4*z=3*b+1 by unfold b;omega]
  exact ⟨_,pos,small,Halving.triple (Halving.halve two) (by unfold b;omega)⟩

theorem before_five (chain : Chain n (pairs k) x) (high : 3≤k) (endAt : k≤4)
    (tag : x%1024=453) (band : Band n n d 8 8) (i : ℕ) :
    Clear n d i ↔ i<12*k+8 := by
  have now := early_clear chain high tag band
  obtain ⟨go,fee⟩ := near chain tag (by decide : 1≤5)
  have bound := below_four chain high tag endAt
  apply at_first now go fee
  have pos : 0<last x := by unfold last;omega
  have rem : last x%3=1 := by unfold last;omega
  let y := (16*last x-1)/3
  have eq : 3*y+1=16*last x := by unfold y;omega
  rw [show 2^(5-1)*last x=3*y+1 by omega,
    show A k+d=A k+d-1+1 by unfold A;omega]
  exact ⟨y,by omega,by omega,Halving.triple ⟨0,rfl,Nat.zero_le _⟩ (by omega)⟩

theorem before_nine (chain : Chain n (pairs k) x) (high : 5≤k) (endAt : k≤8)
    (tag : x%1024=453) (band : Band n n d 8 8) (i : ℕ) :
    Clear n d i ↔ i<12*k+10 := by
  have now := middle_clear chain high tag band
  obtain ⟨go,fee⟩ := near chain tag (by decide : 3≤5)
  have bound := below_eight chain (by omega) tag endAt
  have res : last x%27=13 := by
    obtain ⟨r,rfl⟩ : ∃ r,k=r+3 := ⟨k-3,by omega⟩
    have := (tall chain).2
    unfold last;omega
  apply at_first now go fee
  obtain ⟨p,lo,lt,t,meet,price⟩ := detour (by omega : last x=27*(last x/27)+13) bound
  exact ⟨p,lo,lt,t,meet,by unfold A;omega⟩

def deadline (k : ℕ) := 12*k + if k≤4 then 8 else if k≤8 then 10 else 13

theorem sharp (chain : Chain n (pairs k) x) (high : 3≤k)
    (tag : x%2048=1477) (band : Band n n d 8 8) (i : ℕ) :
    Clear n d i ↔ i<deadline k := by
  have short : x%1024=453 := by omega
  rw [deadline]
  split
  · exact before_five chain high (by omega) short band i
  split
  · exact before_nine chain (by omega) (by omega) short band i
  exact first chain (by omega) tag band i

end CollatzMarks.FiveExit
