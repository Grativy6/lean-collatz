import CollatzMarks.Alternates.Code
import CollatzMarks.Mirror.Witness

/-! Each accepted address has an actual return at the given price.
Check the first meeting in the full rectangle, not only its endpoint. -/
namespace CollatzMarks.Alternates
open ClockCheck Reverse
open private billed doubleLine oddParent from CollatzMarks.Mirror.Witness

def startCode (marked : Bool) (i : Row) := if marked then markCode i else code i
def modulus (marked : Bool) := if marked then 3^44 else 3^41
def originLine (m : Bool) (i : Row) : Line :=
  ⟨293534171136*modulus m,original (startCode m i)⟩
def sourceLine (m : Bool) (i : Row) : Line :=
  if m then ⟨3*2^106,markedBase i⟩ else ⟨2^103,ordinaryBase i⟩
def endLine (m : Bool) (i : Row) : Line :=
  ⟨2*3^32*modulus m, target (startCode m i)/2⟩
def duration (m : Bool) := if m then 180 else 175
def price (m : Bool) := if m then 75 else 73

theorem line_origin (m : Bool) (i : Row) (t : ℕ) :
    (originLine m i).eval t=original (startCode m i+modulus m*t) := by
  simp only [Line.eval,originLine,original]
  ring

theorem smaller (m : Bool) (i : Row) (t : ℕ) :
    (sourceLine m i).eval t < (originLine m i).eval t := by
  exact Nat.add_lt_add_of_le_of_lt
    (Nat.mul_le_mul_right t (show (sourceLine m i).a≤(originLine m i).a by
      cases m <;> cases i <;> decide +kernel))
    (by cases m <;> cases i <;> decide +kernel : (sourceLine m i).b<(originLine m i).b)

theorem checkpoint (i : Row) (t : ℕ) : (sourceLine true i).eval t%12=5 := by
  change (3*2^106*t+markedBase i)%12=5
  rw [Nat.add_mod,Nat.mul_mod (3*2^106),show 3*2^106%12=0 by decide +kernel,
      zero_mul,Nat.zero_mod,zero_add,Nat.mod_mod]
  exact (raw i).2.2.2.2.2.2.2

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

theorem paths (m : Bool) (i : Row) (t : ℕ) :
    Mirror.fresh ((originLine m i).eval t) ((sourceLine m i).eval t) 51 (duration m) ∧
    oddMoves ((sourceLine m i).eval t) (duration m)=price m := by
  have left : check false (oddParent (endLine m i)) (endLine m i) 50 51 (originLine m i)=true := by
    cases m <;> cases i <;> decide +kernel
  have right : check false (doubleLine (endLine m i)) (endLine m i)
      (duration m-1) (duration m) (sourceLine m i)=true := by
    cases m <;> cases i <;> decide +kernel
  have h := ClockGap.certify left right (by cases m <;> cases i <;> decide +kernel) t
  have ct := billed right t
  have fee : oddMoves ((sourceLine m i).eval t) (duration m-1+1)=price m :=
    ct.trans (by cases m <;> cases i <;> decide +kernel)
  have time : duration m-1+1=duration m := by cases m <;> decide
  rw [time] at fee
  rw [time] at h
  exact ⟨⟨h.pointX.trans h.pointY.symm,
    fun a lt b le hit => lt.ne ((h.unique a lt.le b le).mp hit).1⟩,fee⟩

end CollatzMarks.Alternates
