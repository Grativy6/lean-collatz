import CollatzMarks.HistoryPrice.Disclosure

/-! One exact recurrence in the six-family backward tree.
The right-side price and the left-side price can be compared
before the later clock or the orientation is known. -/
namespace CollatzMarks.APath

open Wide Roll Origin Cluster Receiver
open private arrive from CollatzMarks.HistoryPrice.TwoSwapTest

def parent (n : ℕ) := (2*n-2)/3
def further (n : ℕ) := (128*n-11)/27
def key (n : ℕ) := 101*n-11

theorem a_edge {n q r : ℕ} (src : Source q n r) (bits : n%8=7) (lane : n%3=1) :
    ∃ b h, Edge (parent n) b h q := by
  obtain ⟨a,rfl⟩ : ∃ a, n=24*a+7 := ⟨n/24,by omega⟩
  rw [show parent (24*a+7)=(shape 0).start a by
    norm_num [parent,shape,Shape.start];omega]
  exact arrive (i:=0) (a:=a) src

/-- When n is 37 mod 81, only A is possible. -/
theorem forced {n q r x b h : ℕ} (src : Source q n r)
    (lane : n%81=37) (e : Edge x b h q) : x=parent n := by
  obtain ⟨i,a,s,rfl,_,_,lands⟩ := e
  have same := (inverse ..).mp lands
  rw [Origin.unique src] at same
  have eq := (Prod.mk.inj (Option.some.inj same)).1
  rw [eq] at lane ⊢
  fin_cases i <;> norm_num [shape,Shape.old,Shape.start,parent] at lane ⊢ <;> omega

theorem advance {n : ℕ} (bits : n%8=7) (lane : n%81=37) :
    Source (parent n) (further n) 2 ∧ (further n)%8=7 ∧ n≤further n ∧
    further n≤5*n ∧ 27*key (further n)=128*key n := by
  have e : 27*further n+11=128*n := by unfold further;omega
  have p : 3*parent n+2=2*n := by unfold parent;omega
  have unit : further n%12=7 := by omega
  have keyEq : 27*key (further n)=128*key n := by unfold key;omega
  refine ⟨⟨.inl unit,(8*n+1)/27,?_,?_⟩,by omega,by omega,by omega,keyEq⟩ <;>
    norm_num <;> omega

theorem dear {n : ℕ} (bits : n%8=7) (lane : n%81=37) (o : ℕ) :
    n ≤ priceAt o (parent n) := by
  obtain ⟨src,_,le,_⟩ := advance bits lane
  by_cases side : o%2=0
  · rw [priceAt,if_pos side,recovered src]
    exact le
  have a : n=(shape 0).old (n/24) := by norm_num [shape,Shape.old];omega
  have ok : Clear n := by unfold Clear;omega
  have p : parent n=(shape 0).start (n/24) := by norm_num [parent,shape,Shape.start];omega
  have h := by_family 0 (n/24) (a ▸ ok)
  rw [←a,←p] at h
  rw [priceAt,if_neg side]
  exact h

/-- Remove the last edge as in Room B's NineReturns.last, retaining
only the two endpoints and leaving the elapsed counters existential. -/
theorem last {x w k b h : ℕ} (p : Path x (k+1) b h w) :
    ∃ v i j u t, Path x k i j v ∧ Edge v u t w := by
  induction k generalizing x b h with
  | zero =>
    cases p with
    | step e tail =>
      cases tail
      exact ⟨_,_,_,_,_,.stop _,e⟩
  | succ k ih =>
    cases p with
    | step e tail =>
      obtain ⟨v,i,j,u,t,p,f⟩ := ih tail
      exact ⟨_,_,_,_,_,.step e p,f⟩

end CollatzMarks.APath
