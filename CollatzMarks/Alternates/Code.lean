import CollatzMarks.Alternates.Entry
import CollatzMarks.Alternates.Census

/-! The first trit of the fixed input selects one of three inverse
calculations. Only the price and the eligibility question change. -/
namespace CollatzMarks.Alternates
open Mirror Reverse

inductive Row where
  | zero
  | one
  | two
  deriving DecidableEq

def middle : Row → ℕ
  | .zero => 4330047380523476393
  | .one => 4330047380523476383
  | .two => 4330047380523476379

def code : Row → ℕ
  | .zero => 24470399984262094590
  | .one => 14165692732352164576
  | .two => 17338409107022349851

def digit : Row → ℕ
  | .zero => 13
  | .one => 25
  | .two => 8

def markCode (i : Row) := code i+3^41*digit i
def row (q : ℕ) : Row := if q%3=0 then .zero else if q%3=1 then .one else .two

def ordinaryBase : Row → ℕ
  | .zero => 6803919679555742004444645031935
  | .one => 3938727426530745826284868206591
  | .two => 4820891485685914397415682605055

def markedBase : Row → ℕ
  | .zero => 123235184091814755342312691903145
  | .one => 228861197753045889889444897139369
  | .two => 76400471022482307638404166888105

def pivot (i : Row) (q : ℕ) := middle i+2^62*q

theorem raw (i : Row) :
    code i<3^41 ∧ digit i<27 ∧ row (code i)=i ∧
    markCode i<3^44 ∧ row (markCode i)=i ∧
    2^41*(pivot i (code i)+1)=3^41*(ordinaryBase i+1) ∧
    2^44*(pivot i (markCode i)+1)=3^42*(3*markedBase i+5) ∧
    markedBase i%12=5 := by
  cases i <;> decide +kernel

theorem possibilities {x q : ℕ} (visit : (collatzStep^[92]) x=target q)
    (paid : oddMoves x 92=32) : ∃ i, x=pivot i q := by
  have e : (collatzStep^[92]) x=6959420205741716+3^32*(2*(2*q)) := by
    rw [visit,target];ring
  obtain ⟨w,mem,eq⟩ := Alternates.lift e paid
  rw [show 2^(92-32)*(2*(2*q))=2^62*q by ring] at eq
  rw [three_roots] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨.zero,eq⟩
  · exact ⟨.one,eq⟩
  exact ⟨.two,eq⟩

private theorem recover {e b q t : ℕ} {i : Row}
    (h : 2^b*(pivot i q+1) ≡ 2^b*(pivot i t+1) [MOD 3^e]) : q ≡ t [MOD 3^e] := by
  have cop (k : ℕ) := (((by decide : Nat.Coprime 3 2).pow_left e).pow_right k).gcd_eq_one
  have n := h.cancel_left_of_coprime (cop b)
  have s := Nat.ModEq.add_right_cancel' 1 n
  exact (Nat.ModEq.add_left_cancel' (middle i) s).cancel_left_of_coprime (cop 62)

theorem plain_match {q p : ℕ} {i : Row}
    (h : 2^41*(pivot i q+1)=3^41*(p+1)) : q%3^41=code i ∧ row q=i := by
  obtain ⟨lo,_,eq,_,_,base,_⟩ := raw i
  have test : 2^41*(pivot i q+1) ≡ 2^41*(pivot i (code i)+1) [MOD 3^41] := by
    rw [h,base];simp [Nat.ModEq]
  have fine := recover test
  have co : q%3=code i%3 := fine.of_dvd (by decide : 3∣3^41)
  exact ⟨Eq.trans fine (Nat.mod_eq_of_lt lo),by unfold row at *;rw [co];exact eq⟩

private theorem same_phase {p t : ℕ} (h : p%12=5) (g : t%12=5) :
    3^42*(3*p+5) ≡ 3^42*(3*t+5) [MOD 3^44] := by
  have a : 3*p+5 ≡ 3*t+5 [MOD 9] := by unfold Nat.ModEq;omega
  exact a.mul_left' (3^42)

private theorem decode_mark {i : Row} {p q v j : ℕ}
    (h : 2^44*(pivot i q+1)=3^42*(3*p+5))
    (b : 2^44*(pivot i v+1)=3^42*(3*j+5))
    (lo : v<3^44) (e : row v=i) (pm : p%12=5) (jm : j%12=5) :
    q%3^44=v ∧ row q=i := by
  have fine : q ≡ v [MOD 3^44] := by
    apply recover (i:=i) (b:=44)
    rw [h,b]
    exact same_phase pm jm
  have co : q%3=v%3 := fine.of_dvd (by decide : 3∣3^44)
  exact ⟨Eq.trans fine (Nat.mod_eq_of_lt lo),by unfold row at e ⊢;rw [co];exact e⟩

theorem marked_match {q p : ℕ} {i : Row} (m : p%12=5)
    (h : 2^44*(pivot i q+1)=3^42*(3*p+5)) : q%3^44=markCode i ∧ row q=i := by
  obtain ⟨_,_,_,lo,eq,_,base,flag⟩ := raw i
  exact decode_mark h base lo eq m flag

end CollatzMarks.Alternates
