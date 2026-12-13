import CollatzMarks.Spare.Silent

/-! The positive offset uses the original limit. For a negative
offset we may lower the limit by one. The only excluded start is
even and can be halved without spending any odd move. -/
namespace CollatzMarks.Spare
open Entrance Halving IntervalMap Reverse Thin Incoming
variable {x y n r s i b c d a w : ℕ}

theorem lower_limit (odd : n%2=1) (tall : n≤y) : Sender n y d ↔ Sender (n-1) y d := by
  constructor
  · rintro ⟨p,pos,lt,j,go,fee⟩
    by_cases small : p<n-1
    · exact ⟨p,pos,small,j,go,fee⟩
    cases j with
    | zero => rw [Function.iterate_zero_apply] at go;omega
    | succ j =>
      have first : collatzStep p=p/2 := by
        rw [collatzStep,if_pos (by rw [Nat.even_iff];omega)]
      rw [Function.iterate_succ_apply,first] at go
      rw [Nat.add_comm j,oddMoves_add,Function.iterate_one,first] at fee
      exact ⟨p/2,by omega,by omega,j,go,by omega⟩
  rintro ⟨p,pos,lt,go⟩
  exact ⟨p,pos,by omega,go⟩

def readGate (n d b c a w : ℕ) :=
  Pruned.search (gate n b c a w%3^d) d (2^(b+c)) 1 (2*d)

theorem Shape.meter (h : Shape r i b c a w) (q : Stage n r s) (high : 4≤r)
    (size : 6^d<n) : Sender n (gate n b c a w) d ↔ readGate n d b c a w=true := by
  let y := gate n b c a w
  let L := 2^(b+c)
  have positive : 0<L := Nat.two_pow_pos _
  have lo := (h.size high).1
  have par := h.2.1
  have odd : n%2=1 := by have := phase q.turn q.long;omega
  have even := dvd_mul_of_dvd_right (show 2∣n+1 by omega) L
  have bound : L≤L*(n+1) := Nat.le_mul_of_pos_right _ (by omega)
  have min : n<y := by
    have := Nat.le_mul_of_pos_left n positive
    unfold y gate
    change w<L at lo
    change n < if a<2^b then L*(n+1)+w else L*(n+1)-w
    rw [Nat.mul_succ];split <;> omega
  have out : y%2=1 := by
    change w<L at lo
    change (if a<2^b then L*(n+1)+w else L*(n+1)-w)%2=1
    split <;> omega
  rw [readGate,Pruned.agree,semantics (by omega : 0<y) (Nat.mod_add_div y (3^d)).symm]
  by_cases pos : a<2^b
  · have top : y+1≤L*(n+2) := by
      change w<L at lo
      change (if a<2^b then L*(n+1)+w else L*(n+1)-w)+1≤_
      rw [if_pos pos,show n+2=n+1+1 by omega,Nat.mul_succ L (n+1)];omega
    exact Second.exact_bill size.le out positive
      (by unfold gate;rw [if_pos pos];exact Nat.le_add_right ..) top
  rw [lower_limit odd min.le]
  apply Second.exact_bill (by omega : 6^d≤n-1) out positive
  · change w<L at lo
    change L*(n-1+1) ≤ if a<2^b then L*(n+1)+w else L*(n+1)-w
    rw [if_neg pos,Nat.sub_add_cancel (by omega),Nat.mul_succ];omega
  · change w<L at lo
    change (if a<2^b then L*(n+1)+w else L*(n+1)-w)+1≤_
    rw [if_neg pos,show n-1+2=n+1 by omega];omega

theorem Shape.same (h : Shape r i b c a w) (high : 4≤r)
    (same : x ≡ y [MOD 3^d]) : readGate x d b c a w=readGate y d b c a w := by
  have hi := (h.size high).1
  have le (n : ℕ) : w≤2^(b+c)*(n+1) := hi.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have cmp := (same.add_right 1).mul_left (2^(b+c))
  have tag : gate x b c a w%3^d=gate y b c a w%3^d := by
    unfold gate
    split
    · exact cmp.add_right w
    have rel : 2^(b+c)*(x+1)-w+w ≡ 2^(b+c)*(y+1)-w+w [MOD 3^d] := by
      rwa [Nat.sub_add_cancel (le x),Nat.sub_add_cancel (le y)]
    exact rel.add_right_cancel' w
  rw [readGate,readGate,tag]

end CollatzMarks.Spare
