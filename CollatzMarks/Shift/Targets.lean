import CollatzMarks.Shift.ReadScale

/-! Complete tables for five target forms through six odd updates.
All results use the existing ten allowed residues modulo 27. -/
namespace CollatzMarks.ShiftPrice
open TernaryPrice

def mirror4 (n : ℕ) := n%243 ∈ [131,212]
def mirror6 (n : ℕ) := n%2187 ∈ [968,239,797,68]

def early4 (n : ℕ) := n%243 ∈ [41,122]
def early6 (n : ℕ) := n%2187 ∈ [149,1607,2165,1436,1003,274]
def late6 (n : ℕ) := n%2187 ∈ [1823,1094]

def Table (n z : ℕ) (four six : List ℕ) : Prop :=
  ∀ k≤6, Reach n z k ↔
    (4 ≤ k ∧ n%243 ∈ four) ∨ (6 ≤ k ∧ n%2187 ∈ six)

private theorem small_table {a lo hi n z : ℕ} {four six : List ℕ}
    (band : Band n z a) (eq : z+lo=2^a*n+hi)
    (big : 4478976<n) (ok : n%27 ∈ Guards.ternary)
    (none : raw a lo hi 1=[])
    (computed : [newRows a lo hi 2,newRows a lo hi 3,newRows a lo hi 4,
      newRows a lo hi 5,newRows a lo hi 6]=[[],[],four,[],six]) :
    Table n z four six := by
  simp only [List.cons.injEq] at computed
  obtain ⟨c2,c3,c4,c5,c6,_⟩ := computed
  have b1 : flags a lo hi n 1=false := by simp [flags,none]
  have b2 := extend (by decide : 1≤1) ok a lo hi
  have b3 := extend (by decide : 1≤2) ok a lo hi
  have b4 := extend (by decide : 1≤3) ok a lo hi
  have b5 := extend (by decide : 1≤4) ok a lo hi
  have b6 := extend (by decide : 1≤5) ok a lo hi
  intro k cap
  rw [exact_flags band eq big (by omega : k≤7620)]
  interval_cases k
  · simp [flags]
  · simp [b1]
  · rw [b2,b1,c2];simp
  · rw [b3,b2,b1,c2,c3];simp
  · rw [b4,b3,b2,b1,c2,c3,c4];simp
  · rw [b5,b4,b3,b2,b1,c2,c3,c4,c5];simp
  · rw [b6,b5,b4,b3,b2,b1,c2,c3,c4,c5,c6];simp

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem mirror {n : ℕ} (odd : n%2=1) (big : 4478976<n) (ok : n%27 ∈ Guards.ternary) :
    Table n (2*n+1) [131,212] [968,239,797,68] :=
  small_table (a:=1) (lo:=0) (hi:=1) ⟨odd,by omega,by omega,by omega,by omega⟩
    (by omega) big ok (by decide) (by decide +kernel)

theorem early {n : ℕ} (odd : n%2=1) (big : 4478976<n) (ok : n%27 ∈ Guards.ternary) :
    Table n (4*n-3) [41,122] [149,1607,2165,1436,1003,274] :=
  small_table (a:=2) (lo:=3) (hi:=0) ⟨odd,by omega,by omega,by omega,by omega⟩
    (by omega) big ok (by decide) (by decide +kernel)

theorem late {n : ℕ} (odd : n%2=1) (big : 4478976<n) (ok : n%27 ∈ Guards.ternary) :
    Table n (8*n-5) [] [1823,1094] :=
  small_table (a:=3) (lo:=5) (hi:=0) ⟨odd,by omega,by omega,by omega,by omega⟩
    (by omega) big ok (by decide) (by decide +kernel)

theorem plus_one {n : ℕ} (odd : n%2=1) (big : 4478976<n) (ok : n%27 ∈ Guards.ternary) :
    Table n (8*n+1) [] [] :=
  small_table (a:=3) (lo:=0) (hi:=1) ⟨odd,by omega,by omega,by omega,by omega⟩
    (by omega) big ok (by decide) (by decide +kernel)

theorem plus_three {n : ℕ} (odd : n%2=1) (big : 4478976<n) (ok : n%27 ∈ Guards.ternary) :
    Table n (8*n+3) [] [] :=
  small_table (a:=3) (lo:=0) (hi:=3) ⟨odd,by omega,by omega,by omega,by omega⟩
    (by omega) big ok (by decide) (by decide +kernel)

end CollatzMarks.ShiftPrice
