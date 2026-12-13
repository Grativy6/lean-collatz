import CollatzMarks.Mixed.Eleventh
import CollatzMarks.Mixed.Phases

/-! A smaller visitor can arrive by way of the second member of
the pair. No power-of-two restriction on the visitor. -/
namespace CollatzMarks.Entrance
open Reverse IntervalMap PairArrival Spectrum
variable {k r p u m : ℕ}

def Direct (p y t a : ℕ) :=
  (collatzStep^[t]) p=y ∧ oddMoves p t=a

/-- x is the original plus one. -/
def gate (x : ℕ) := decide (x%3=0 ∨ x%9=5 ∨ x%81=61)

def witness (k : ℕ) := if k%3=2 then 2*(k/3)+1 else
  if k%9=4 then 8*(k/9)+3 else 64*(k/81)+47

def Route (k p : ℕ) := Direct p k 2 1 ∨ Direct p k 5 2 ∨ Direct p (2*k+1) 9 4

theorem way (yes : gate (k+1)=true) :
    0<witness k ∧ witness k<k ∧ Route k (witness k) := by
  rw [gate,decide_eq_true_eq] at yes
  unfold witness
  split
  · have h := path (s:=1) (x:=1) (a:=1) (y:=2) (by decide +kernel) (k/3)
    rw [show 3^1*(k/3)+2=k by omega] at h
    exact ⟨by omega,by omega,.inl h⟩
  split
  · have h := path (s:=3) (x:=3) (a:=2) (y:=4) (by decide +kernel) (k/9)
    rw [show 3^2*(k/9)+4=k by omega] at h
    exact ⟨by omega,by omega,.inr (.inl h)⟩
  have h := path (s:=5) (x:=47) (a:=4) (y:=121) (by decide +kernel) (2*(k/81))
  rw [show 2^5*(2*(k/81))+47=64*(k/81)+47 by ring,
    show 3^4*(2*(k/81))+121=2*k+1 by omega] at h
  exact ⟨by omega,by omega,.inr (.inr h)⟩

theorem Route.use (h : Route k p) (turn : Turn k r) (long : 2≤r) :
    Seen p k 4 (2*r+3) ∧
      ∃ i≤2*r+2, ∃ j≤2*r+12, (collatzStep^[i]) k=(collatzStep^[j]) p := by
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact ⟨⟨0,by omega,2,a,by rw [b];omega⟩,0,by omega,2,by omega,a.symm⟩
  · exact ⟨⟨0,by omega,5,a,by rw [b];omega⟩,0,by omega,5,by omega,a.symm⟩
  have right : Seen p (2*k+1) 4 (2*r+3) := ⟨0,by omega,9,a,by rw [b];omega⟩
  refine ⟨((common turn long).mpr right).extend (by omega),2*r+2,le_rfl,2*r+3+9,by omega,?_⟩
  rw [Function.iterate_add_apply collatzStep _ 9 p,a,(left_path turn).1,(pair_path turn long (.inr rfl)).1]

private def reachable (side z : ℕ) : Bool :=
  (List.range 54).any fun j => 3^j*side%4 == 3 && gate (2^j*z)

set_option maxRecDepth 10000 in
private theorem phases :
    (List.range 81).all (fun x => reachable 1 x && reachable 3 x)=true := by decide +kernel

theorem pick (odd : u%2=1) (m : ℕ) :
    ∃ r, m≤r ∧ r<m+54 ∧ 3^r*u%4=3 ∧ gate (2^r*u)=true := by
  let v := 3^m*u
  let w := 2^m*u
  have par : v%2=1 := Nat.odd_iff.mp (((show Odd (3:ℕ) by decide).pow (n:=m)).mul
    (Nat.odd_iff.mpr odd))
  have row := List.all_eq_true.mp phases (w%81) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true] at row
  have ok : reachable (v%4) (w%81)=true := by
    rcases show v%4=1 ∨ v%4=3 by omega with e|e
    · rw [e];exact row.1
    rw [e];exact row.2
  unfold reachable at ok
  obtain ⟨j,hi,yes⟩ := List.any_eq_true.mp ok
  rw [List.mem_range] at hi
  rw [Bool.and_eq_true,beq_iff_eq] at yes
  have a : 3^j*(v%4)%4=3^j*v%4 := (Nat.mod_modEq v 4).mul_left _
  have h := (Nat.mod_modEq w 81).mul_left (2^j)
  have c : 2^j*(w%81)%3=2^j*w%3 := h.of_dvd (by decide : 3∣81)
  have d : 2^j*(w%81)%9=2^j*w%9 := h.of_dvd (by decide : 9∣81)
  have e : 2^j*(w%81)%81=2^j*w%81 := h
  simp only [gate,a,c,d,e] at yes
  refine ⟨j+m,by omega,by omega,?_⟩
  rw [pow_add,pow_add,Nat.mul_assoc,Nat.mul_assoc (2^j)]
  exact yes

theorem selected {u r : ℕ} (odd : u%2=1) (side : 3^r*u%4=3) :
    Turn (start u r) r := by
  have pos : 0<u := by omega
  have tag := start_eq pos r
  exact ⟨u,tag,odd,by have := ExitBudget.end_eq tag;omega⟩

theorem obtain_route (odd : u%2=1) (m : ℕ) :
    ∃ r, m≤r ∧ r<m+54 ∧ Turn (start u r) r ∧
    let k := start u r
    let p := witness k
    0<p ∧ p<k ∧ Route k p := by
  obtain ⟨r,lo,hi,side,ok⟩ := pick odd m
  have pos : 0<u := by omega
  rw [←start_eq pos r] at ok
  exact ⟨r,lo,hi,selected odd side,way ok⟩

end CollatzMarks.Entrance
