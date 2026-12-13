import CollatzMarks.FiveExit.Schedule

/-! The original may first meet a smaller orbit at the same relative
tick while the shortest visitor clock changes. The lower bounds on
the visitor clock hold even with no restriction on odd moves. -/
namespace CollatzMarks.FiveExit.Fork
open Beyond
variable {n k m d : ℕ}

def Shortest (n k h : ℕ) : Prop :=
  (∃ p>0, p<n ∧ (collatzStep^[h]) p=(collatzStep^[12*k+16]) n) ∧
  ∀ p<n, ∀ i<h, (collatzStep^[i]) p≠(collatzStep^[12*k+16]) n

private theorem height (c : Track n k m) (high : 12≤k) (r : m%16=14) :
    n<18*(m/16)+16 ∧ (k=14 → 4*n<18*(m/16)+16) := by
  have g : Scene n k (2048*m+453) (9*m+2) ⟨10,2,71,156,16,12⟩ :=
    ⟨c,high,by omega,by norm_num [code];omega,.inr (by omega),by decide +kernel⟩
  have positive : 0<n := by have := c.head;omega
  constructor
  · have h : 65*n≤8*(9*m+2) := g.big.2
    omega
  intro eq
  have g' : Scene n k (2048*m+453) (9*m+2) ⟨10,2,71,156,64,14⟩ :=
    ⟨c,(by omega : 14≤k),by omega,by norm_num [code];omega,.inr (by omega),by decide +kernel⟩
  have h : 257*n≤8*(9*m+2) := g'.big.2
  omega

private theorem couple (p i : ℕ) (le : i<3) : (collatzStep^[i]) p≤3*p+1 := by
  interval_cases i
  · simp;omega
  · rw [Function.iterate_one,collatzStep];split <;> omega
  change collatzStep (collatzStep p)≤_
  by_cases ev : Even p
  · conv_lhs => arg 1;rw [collatzStep,if_pos ev]
    rw [collatzStep]
    split <;> omega
  conv_lhs => arg 1;rw [collatzStep,if_neg ev]
  rw [collatzStep,if_pos (by rw [Nat.even_iff] at ev ⊢;omega)]
  omega

theorem shortest (c : Track n k m) (high : 12≤k) (low : k≤14)
    (r : m%16=14) : Shortest n k (if k=14 then 3 else 1) := by
  obtain ⟨go,hit⟩ := third_path c r
  obtain ⟨large,top⟩ := height c high r
  unfold Shortest
  rw [go]
  split
  · rename_i eq
    have small : 9*m+2<36*n := start_lt c (by omega) (by subst k;decide +kernel)
    refine ⟨⟨_,by omega,by omega,hit⟩,?_⟩
    intro p lt i before
    have := couple p i before
    omega
  have small : 9*m+2<24*n :=
    start_lt c (by omega) (by have upper : k≤13 := by omega
                              clear * - high upper
                              interval_cases k <;> decide +kernel)
  refine ⟨⟨6*(m/16)+5,by omega,by omega,?_⟩,?_⟩
  · rw [Function.iterate_one,collatzStep,if_neg (by rw [Nat.even_iff];omega)]
    omega
  intro p lt i before
  rw [show i=0 by omega,Function.iterate_zero_apply];omega

theorem two_clocks (c : Track n k m) (high : 12≤k) (low : k≤14) (r : m%16=14)
    (tag : n%3^d≤1) :
    First n k d 16 ∧ Shortest n k (if k=14 then 3 else 1) ∧
      ∀ i≤12*k+16, n≤(collatzStep^[i]) n := by
  have first := third_arrival c high low r (wide c.head tag (by decide) (by decide))
  refine ⟨first,shortest c high low r,?_⟩
  intro i le
  rcases le.eq_or_lt with eq|lt
  · rw [eq,(third_path c r).1]
    exact (height c high r).1.le
  by_contra! drop
  have pos : 0<n := by omega
  exact (first i).mpr lt _ (IntervalMap.iter_pos pos i) drop
    ⟨i,le_rfl,0,rfl,by rw [Reverse.oddMoves];omega⟩

end CollatzMarks.FiveExit.Fork
